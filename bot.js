#!/usr/bin/env node
/* TA Terminal — Telegram alert bot (GitHub Actions version)
 * Reuses EXACT dashboard logic + continuation engine (pumps & dumps).
 * Runs on GitHub Actions schedule (free for public repos).
 */

const TFS=[{key:"15m",label:"15M"},{key:"1h",label:"1H"},{key:"4h",label:"4H"},{key:"1d",label:"1D"}];
let _btcCache=null,_btcCacheTs=0;
const RSI=(c,p)=>rsi(c,p);
const sleep=(ms)=>new Promise(r=>setTimeout(r,ms));
const fs=require('fs');

const CONFIG={
  botToken: process.env.TG_BOT_TOKEN||'',
  chatId:   process.env.TG_CHAT_ID||'',
  pool:     process.env.SCAN_POOL||'volume',
  limit:    parseInt(process.env.SCAN_LIMIT||'100',10),
  minVolM:  parseFloat(process.env.MIN_VOL_M||'20'),
  threshold:parseInt(process.env.MIN_CHECKLIST||'5',10),
  onlySignal:(process.env.ONLY_SIGNAL||'true')==='true',
};

// ====== DASHBOARD CORE (extracted verbatim) ======
function sma(v,p){if(v.length<p)return null;return v.slice(v.length-p).reduce((a,b)=>a+b,0)/p;}

function rsi(v,p){if(v.length<p+1)return null;let g=0,l=0;for(let i=v.length-p;i<v.length;i++){const d=v[i]-v[i-1];if(d>=0)g+=d;else l-=d;}const ag=g/p,al=l/p;if(al===0)return 100;return 100-100/(1+ag/al);}

function rsiSeries(closes,p){const out=[];for(let i=p;i<=closes.length;i++){out.push(rsi(closes.slice(0,i),p));}return out;}

function emaLast(v,p){const s=emaSeries(v,p);return s.length?s[s.length-1]:null;}

function emaSeries(v,p){if(v.length<p)return[];const k=2/(p+1);let e=v.slice(0,p).reduce((a,b)=>a+b,0)/p;const out=[e];for(let i=p;i<v.length;i++){e=v[i]*k+e*(1-k);out.push(e);}return out;}

function calcMACD(v){const fast=emaSeries(v,12),slow=emaSeries(v,26);if(!fast.length||!slow.length)return null;const off=fast.length-slow.length;const difs=slow.map((s,i)=>fast[i+off]-s);const dif=difs[difs.length-1];const dea=emaLast(difs,9);if(dea===null)return{dif,dea:null,hist:null};return{dif,dea,hist:2*(dif-dea)};}

function calcBollinger(closes,p=20,mult=2){
  if(closes.length<p)return null;const slice=closes.slice(-p);
  const sortedSlice=[...slice].sort((a,b)=>a-b);const med=sortedSlice[Math.floor(sortedSlice.length/2)];
  const cleanedSlice=slice.map(v=>(med>0&&(Math.abs(v-med)/med)>0.6)?med:v);
  const mid=cleanedSlice.reduce((a,b)=>a+b,0)/p;const std=Math.sqrt(cleanedSlice.map(x=>(x-mid)**2).reduce((a,b)=>a+b,0)/p);
  return{upper:mid+mult*std,mid,lower:Math.max(0,mid-mult*std),std,width:(mult*2*std)/mid*100};
}

function calcATR(candles,p=14){
  if(candles.length<p+1)return null;const trs=[];
  for(let i=1;i<candles.length;i++){const c=candles[i],prev=candles[i-1];trs.push({tr:Math.max(c.high-c.low,Math.abs(c.high-prev.close),Math.abs(c.low-prev.close)),price:c.close});}
  const recent=trs.slice(-p);const trValues=recent.map(x=>x.tr);const sorted=[...trValues].sort((a,b)=>a-b);const median=sorted[Math.floor(sorted.length/2)];
  const cleaned=recent.map(x=>{const absCapBreached=x.price>0&&(x.tr/x.price)>0.4;const relCapBreached=median>0&&x.tr>median*5;return(absCapBreached||relCapBreached)?median:x.tr;});
  return cleaned.reduce((a,b)=>a+b,0)/p;
}

function detectDivergence(candles,rsiVals,lookback=20){
  const n=Math.min(candles.length,rsiVals.length,lookback);const priceSlice=candles.slice(-n).map(c=>c.close);const rsiSlice=rsiVals.slice(-n);
  function localExtremes(arr,isHigh){const pts=[];for(let i=1;i<arr.length-1;i++){if(isHigh&&arr[i]>arr[i-1]&&arr[i]>arr[i+1])pts.push({i,v:arr[i]});if(!isHigh&&arr[i]<arr[i-1]&&arr[i]<arr[i+1])pts.push({i,v:arr[i]});}return pts.slice(-2);}
  const priceHighs=localExtremes(priceSlice,true);const priceLows=localExtremes(priceSlice,false);const rsiHighs=localExtremes(rsiSlice,true);const rsiLows=localExtremes(rsiSlice,false);
  let bearDiv=false,bullDiv=false,hiddenBullDiv=false,hiddenBearDiv=false;
  if(priceHighs.length>=2&&rsiHighs.length>=2){if(priceHighs[1].v>priceHighs[0].v&&rsiHighs[1].v<rsiHighs[0].v)bearDiv=true;}
  if(priceLows.length>=2&&rsiLows.length>=2){if(priceLows[1].v<priceLows[0].v&&rsiLows[1].v>rsiLows[0].v)bullDiv=true;}
  if(priceLows.length>=2&&rsiLows.length>=2){if(priceLows[1].v>priceLows[0].v&&rsiLows[1].v<rsiLows[0].v)hiddenBullDiv=true;}
  if(priceHighs.length>=2&&rsiHighs.length>=2){if(priceHighs[1].v<priceHighs[0].v&&rsiHighs[1].v>rsiHighs[0].v)hiddenBearDiv=true;}
  return{bearDiv,bullDiv,hiddenBullDiv,hiddenBearDiv};
}

function detectRegime(candles,boll){
  if(!candles||candles.length<20||!boll)return{regime:'unknown',confidence:0};
  const closes=candles.map(c=>c.close);const recent20=closes.slice(-20);const first=recent20[0],last=recent20[recent20.length-1];const netMove=Math.abs((last-first)/first*100);
  let totalMove=0;for(let i=1;i<recent20.length;i++){totalMove+=Math.abs(recent20[i]-recent20[i-1]);}
  const totalMovePct=totalMove/first*100;const efficiency=totalMovePct>0?netMove/totalMovePct:0;const bollWidth=boll.width;let regime,warning;
  if(efficiency>0.4&&netMove>3){regime='Trend';warning=false;}
  else if(bollWidth<4){regime='Squeeze (accumulation before move)';warning=false;}
  else{regime='Low-efficiency range';warning=true;}
  return{regime,efficiency:(efficiency*100).toFixed(0),warning,netMove:netMove.toFixed(1)};
}

function detectLiquidityVoids(candles,currentPrice,atr){
  // Liquidity void: свеча с большим телом (>1.5×ATR) на низком объёме (<0.7x avg).
  // Цена "проскочила" этот диапазон без торговли → склонна вернуться и пролететь снова.
  if(!candles||candles.length<20||!atr)return[];
  const vols=candles.map(c=>c.qvol);const avgVol=vols.reduce((a,b)=>a+b,0)/vols.length;
  const voids=[];
  for(let i=1;i<candles.length;i++){
    const c=candles[i];const body=Math.abs(c.close-c.open);const volRatio=c.qvol/avgVol;
    if(body>1.5*atr&&volRatio<0.7){
      const top=Math.max(c.open,c.close),bottom=Math.min(c.open,c.close);
      const mid=(top+bottom)/2;
      voids.push({top,bottom,mid,bodyAtr:(body/atr).toFixed(1),volRatio:volRatio.toFixed(2),
        dir:c.close>c.open?'up':'down',distPct:distPct(mid,currentPrice),filled:false});
    }
  }
  // Помечаем "заполненные" (цена уже вернулась внутрь) и оставляем только незакрытые рядом
  const fresh=voids.filter(v=>{
    // void актуален если текущая цена ВНЕ его диапазона (не зашла внутрь после)
    const inside=currentPrice<=v.top&&currentPrice>=v.bottom;
    return !inside&&Math.abs(v.distPct)<40; // в пределах 40% от цены
  });
  // дедуп близких зон
  const dedup=[];
  for(const v of fresh){const dup=dedup.find(x=>Math.abs(x.mid-v.mid)/v.mid<0.02);if(!dup)dedup.push(v);}
  // сортируем по близости, берём 3 сверху и 3 снизу
  const above=dedup.filter(v=>v.mid>currentPrice).sort((a,b)=>a.mid-b.mid).slice(0,2);
  const below=dedup.filter(v=>v.mid<currentPrice).sort((a,b)=>b.mid-a.mid).slice(0,2);
  return [...above,...below].sort((a,b)=>b.mid-a.mid);
}

function localExtremes(arr,isHigh){const pts=[];for(let i=1;i<arr.length-1;i++){if(isHigh&&arr[i]>arr[i-1]&&arr[i]>arr[i+1])pts.push({i,v:arr[i]});if(!isHigh&&arr[i]<arr[i-1]&&arr[i]<arr[i+1])pts.push({i,v:arr[i]});}return pts.slice(-2);}

function getVolumeZones(candles,currentPrice){
  if(!candles||candles.length<10)return[];
  const filtered=candles.filter(c=>{const mid=(c.high+c.low)/2;const distPctAbs=Math.abs((mid-currentPrice)/currentPrice*100);return distPctAbs<60;});
  if(filtered.length<5)return[];
  const withScore=filtered.map(c=>({price:(c.high+c.low)/2,high:c.high,low:c.low,vol:c.qvol,isBull:c.close>=c.open}));
  const sorted=[...withScore].sort((a,b)=>b.vol-a.vol);const topCount=Math.max(2,Math.floor(sorted.length*0.2));const topVolCandles=sorted.slice(0,topCount);
  const zones=[];
  for(const c of topVolCandles){const existing=zones.find(z=>Math.abs(z.price-c.price)/c.price<0.01);if(existing){existing.totalVol+=c.vol;existing.count+=1;existing.bullCount+=c.isBull?1:0;}else{zones.push({price:c.price,totalVol:c.vol,count:1,bullCount:c.isBull?1:0});}}
  zones.sort((a,b)=>b.totalVol-a.totalVol);
  return zones.slice(0,3).map(z=>({price:z.price,distPct:distPct(z.price,currentPrice),totalVol:z.totalVol,bias:z.bullCount/z.count>0.6?'buying':z.bullCount/z.count<0.4?'selling':'mixed'}));
}

function candleSummary(candles){
  const n=candles.length;let bulls=0,bears=0,dojis=0,volUp=0,volDn=0;
  const closes=candles.map(c=>c.close);const vols=candles.map(c=>c.qvol);const avgVol=vols.reduce((a,b)=>a+b,0)/n;
  const half=Math.floor(n/2);const f=closes.slice(0,half).reduce((a,b)=>a+b,0)/half;const s=closes.slice(half).reduce((a,b)=>a+b,0)/(n-half);
  const trend=s>f*1.005?'bullish':s<f*0.995?'bearish':'sideways';const last=candles[n-1];
  let consec=1;for(let i=n-2;i>=0;i--){if((candles[i].close>candles[i].open)===(last.close>last.open))consec++;else break;}
  let upperWicks=0,lowerWicks=0;const last5=candles.slice(-Math.min(5,n));
  for(const c of last5){const r=c.high-c.low||1;if((c.high-Math.max(c.open,c.close))/r>0.35)upperWicks++;if((Math.min(c.open,c.close)-c.low)/r>0.35)lowerWicks++;}
  for(const c of candles){const body=Math.abs(c.close-c.open),range=c.high-c.low||1;if(body/range<0.1)dojis++;else if(c.close>=c.open)bulls++;else bears++;if(c.close>=c.open)volUp+=c.qvol;else volDn+=c.qvol;}
  const biggest=candles.reduce((a,b)=>Math.abs(b.close-b.open)>Math.abs(a.close-a.open)?b:a);
  const lc=last;const lcR=lc.high-lc.low||1;const lcB=Math.abs(lc.close-lc.open);const lcU=(lc.high-Math.max(lc.open,lc.close))/lcR;const lcL=(Math.min(lc.open,lc.close)-lc.low)/lcR;
  let lcType='';
  if(lcB/lcR<0.1)lcType='doji';
  else if(lcB/lcR>0.7)lcType=lc.close>lc.open?'bullish marubozu':'bearish marubozu';
  else if(lcU>0.5&&lcB/lcR<0.3)lcType='shooting star↓';
  else if(lcL>0.5&&lcB/lcR<0.3)lcType='hammer↑';
  else lcType=lc.close>lc.open?'bullish':'bearish';
  return{n,bulls,bears,dojis,trend,consec,consecDir:last.close>last.open?'bullish':'bearish',volUp,volDn,upperWicks,lowerWicks,last5len:last5.length,biggestDir:biggest.close>biggest.open?'bullish':'bearish',biggestPct:Math.abs(biggest.close-biggest.open)/biggest.open*100,lcType,lcBodyPct:lcB/lcR*100,lcUpper:lcU*100,lcLower:lcL*100,lc};
}

function analyzeOI(oiHist,priceChangePct){
  if(!oiHist||oiHist.length<2)return null;
  const first=parseFloat(oiHist[0].sumOpenInterest);const last=parseFloat(oiHist[oiHist.length-1].sumOpenInterest);if(!first)return null;
  const oiChangePct=((last-first)/first*100);let signal;
  const priceUp=priceChangePct>0.1;const priceDown=priceChangePct<-0.1;const oiUp=oiChangePct>1;const oiDown=oiChangePct<-1;
  if(priceUp&&oiUp)signal='New demand (price & OI rising together)';
  else if(priceUp&&oiDown)signal='⚠ Short squeeze possible (price up, OI down — shorts closing, not new buys)';
  else if(priceDown&&oiUp)signal='New shorts building (price down, OI up)';
  else if(priceDown&&oiDown)signal='⚠ Long squeeze / capitulation (price down, OI down — longs closing)';
  else signal='Neutral, OI stable';
  return{oiChangePct:oiChangePct.toFixed(2),signal,last};
}

function computeTakerDelta(trades){
  if(!trades||!trades.length)return null;let buyVol=0,sellVol=0;
  for(const t of trades){const qty=parseFloat(t.q)*parseFloat(t.p);if(t.m===false)buyVol+=qty;else sellVol+=qty;}
  const total=buyVol+sellVol;const buyPct=total>0?(buyVol/total*100):50;
  return{buyVol,sellVol,buyPct:buyPct.toFixed(0),sellPct:(100-buyPct).toFixed(0),total};
}

function estimateLiqZones(price){
  const levs=[10,25,50];
  return{longLiqs:levs.map(L=>({lev:L,price:price*(1-1/L)})),shortLiqs:levs.map(L=>({lev:L,price:price*(1+1/L)}))};
}

function getKeyLevels(candles,price){
  const highs=candles.map(c=>c.high);const lows=candles.map(c=>c.low);const levels=[];
  for(let i=2;i<candles.length-2;i++){if(highs[i]>highs[i-1]&&highs[i]>highs[i-2]&&highs[i]>highs[i+1]&&highs[i]>highs[i+2])levels.push({price:highs[i],type:'High'});}
  for(let i=2;i<candles.length-2;i++){if(lows[i]<lows[i-1]&&lows[i]<lows[i-2]&&lows[i]<lows[i+1]&&lows[i]<lows[i+2])levels.push({price:lows[i],type:'Low'});}
  const deduped=[];for(const l of levels){const dup=deduped.find(x=>Math.abs(x.price-l.price)/l.price<0.005);if(!dup)deduped.push(l);}
  deduped.sort((a,b)=>a.price-b.price);
  const below=deduped.filter(l=>l.price<price).slice(-3);const above=deduped.filter(l=>l.price>price).slice(0,3);
  return{below,above};
}

function fmtPriceSmart(p){if(p==null||isNaN(p))return'—';p=parseFloat(p);if(p>=1000)return p.toFixed(2);if(p>=1)return p.toFixed(4);if(p>=0.01)return p.toFixed(5);return p.toFixed(7);}

function classifySkip(dq){
  if(!dq)return null;
  const s=dq.toLowerCase();
  // hard block — не торговать, структурный запрет
  if(s.includes('vertical spike')||s.includes('vertical drop')||s.includes('overbought (extreme)')||s.includes('oversold (extreme)')||s.includes('oversold extreme'))return{tag:'hard-block',label:'⛔ hard block',hint:'structural — do not trade until it cools'};
  // ждать BTC
  if(s.includes('btc'))return{tag:'wait-btc',label:'⏸ wait BTC',hint:'context block — clears when BTC stabilizes'};
  // ждать объём
  if(s.includes('dead volume'))return{tag:'wait-volume',label:'⏳ wait volume',hint:'no liquidity — wait for activity, direction may be fine'};
  // ждать лучшую цену / нет места
  if(s.includes('no room')||s.includes('late')||s.includes('upper third')||s.includes('lower third'))return{tag:'wait-price',label:'⏲ wait price',hint:'poor R/R here — wait for better entry'};
  // активный памп/дамп
  if(s.includes('active pump')||s.includes('active dump'))return{tag:'wait-reversal',label:'⏸ wait reversal',hint:'momentum still alive — wait for exhaustion'};
  // прочее (taker, OI)
  return{tag:'soft',label:'• soft skip',hint:'condition missing — may clear soon'};
}

function computeSignalScore(a){
  const d15=a.tfData['15m'],d1h=a.tfData['1h'],d4=a.tfData['4h'],d1=a.tfData['1d'];
  const hi=d1.hi50,lo=d1.lo50,price=a.price;
  const range=hi-lo||1;
  const pos=(price-lo)/range; // 0=дно диапазона, 1=верх
  const inLower=pos<0.34, inUpper=pos>0.66;
  // реверсивные свечи
  const lc15=d15.summary.lcType;
  const bullRev=/hammer|bullish marubozu/.test(lc15);
  const bearRev=/shooting star|bearish marubozu/.test(lc15);
  // дивергенции (4H или 1D)
  const bullDiv=d4.div.bullDiv||d4.div.hiddenBullDiv||d1.div.bullDiv||d1.div.hiddenBullDiv;
  const bearDiv=d4.div.bearDiv||d4.div.hiddenBearDiv||d1.div.bearDiv||d1.div.hiddenBearDiv;
  // RSI экстремумы — с указанием ТФ для понятного вердикта
  let rsiHighTF=null,rsiLowTF=null;
  if(d15.r6>=80)rsiHighTF='15M';else if(d4.r6>=80)rsiHighTF='4H';else if(d1.r6>=80)rsiHighTF='1D';
  if(d15.r6<=20)rsiLowTF='15M';else if(d4.r6<=20)rsiLowTF='4H';else if(d1.r6<=20)rsiLowTF='1D';
  const rsiHighExtreme=rsiHighTF!==null;
  const rsiLowExtreme=rsiLowTF!==null;
  const rsiHighVal=rsiHighTF==='15M'?d15.r6:rsiHighTF==='4H'?d4.r6:rsiHighTF==='1D'?d1.r6:null;
  const rsiLowVal=rsiLowTF==='15M'?d15.r6:rsiLowTF==='4H'?d4.r6:rsiLowTF==='1D'?d1.r6:null;
  // RSI 15M ровно 0 или 100 = отвесное движение ПРЯМО СЕЙЧАС, не разворотная точка.
  // Дисквалит оба направления — ждать стабилизации (зелёной/красной свечи).
  const absExtremeLow=(d15.r6!=null&&d15.r6<=3)||(d1h.r6!=null&&d1h.r6<=3)||(d4.r6!=null&&d4.r6<=3)||(d1.r6!=null&&d1.r6<=3);
  const absExtremeHigh=(d15.r6!=null&&d15.r6>=97)||(d1h.r6!=null&&d1h.r6>=97)||(d4.r6!=null&&d4.r6>=97)||(d1.r6!=null&&d1.r6>=97);
  const absExtremeLowTF=(d15.r6!=null&&d15.r6<=3)?'15M':(d1h.r6!=null&&d1h.r6<=3)?'1H':(d4.r6!=null&&d4.r6<=3)?'4H':'1D';
  const absExtremeHighTF=(d15.r6!=null&&d15.r6>=97)?'15M':(d1h.r6!=null&&d1h.r6>=97)?'1H':(d4.r6!=null&&d4.r6>=97)?'4H':'1D';
  const vol15=d15.volRatio;
  // order-flow (может отсутствовать в lite)
  const tBuy=a.takerDelta?parseInt(a.takerDelta.buyPct):null;
  const tSell=a.takerDelta?parseInt(a.takerDelta.sellPct):null;
  const oiNewShorts=a.oiAnalysis&&a.oiAnalysis.signal.includes('New shorts');
  const oiDemand=a.oiAnalysis&&a.oiAnalysis.signal.includes('New demand');
  const fundNeg=a.fundingRate!=null&&a.fundingRate<-0.005;
  const fundPosHi=a.fundingRate!=null&&a.fundingRate>0.03;
  // R/R до ближайшего уровня
  const resAbove=d1h.levels.above[0]?d1h.levels.above[0].price:null;
  const supBelow=d1h.levels.below[0]?d1h.levels.below[0].price:null;
  const atr=d15.atr||price*0.005;
  const rrLong=resAbove?((resAbove-price)/(1.5*atr)):0;
  const rrShort=supBelow?((price-supBelow)/(1.5*atr)):0;

  const vol4hAnomaly=d4.volRatio>5;
  // Liquidity void как магнит-цель: void ВВЕРХУ поддерживает лонг, ВНИЗУ — шорт.
  const voids4h=d4.liqVoids||[],voids1d=d1.liqVoids||[];
  const allVoids=[...voids4h,...voids1d];
  const voidAbove=allVoids.some(v=>v.mid>price&&v.distPct<25); // пустота вверху в пределах 25%
  const voidBelow=allVoids.some(v=>v.mid<price&&v.distPct>-25);
  // ===== LONG =====
  // Активный дамп: новые шорты набираются + сильный приток объёма + цена на дне +
  // медвежья маруботзу. Лонговать ЭТО = ловить нож. Ждать стабилизации.
  const activeDump=oiNewShorts&&(vol4hAnomaly||d15.summary.lcType.includes('bearish marubozu'))&&d1.r6<=20;
  let longS=0, longDQ=null;
  // BTC обвал: 1H+4H bearish И 24h < -2% — лонговать бета-альты опасно (нож в обвале)
  const isMetalOrStable=/PAXG|XAUT|XAG|GOLD|TUSD|USDC|FDUSD/.test(a.sym||'');
  const btcDumping=!isMetalOrStable&&a.btcCtx&&a.btcCtx.btcBearish&&a.btcCtx.change24!=null&&a.btcCtx.change24<-2;
  if(absExtremeHigh)longDQ='RSI '+absExtremeHighTF+'≈100 — vertical spike, wait for red candle';
  else if(absExtremeLow)longDQ='RSI '+absExtremeLowTF+'≈0 — vertical drop, wait for green candle';
  else if(btcDumping)longDQ='BTC dumping ('+a.btcCtx.change24.toFixed(1)+'%) — alt long risky, wait for BTC bottom';
  else if(activeDump)longDQ='active dump (shorts building, abnormal volume) — wait for bottom';
  else if(rsiHighExtreme)longDQ='RSI '+rsiHighTF+'='+rsiHighVal.toFixed(0)+' overbought (extreme)';
  else if(tBuy!=null&&tBuy<40)longDQ='taker selling (buy only '+tBuy+'%)';
  else if(vol15<0.3)longDQ='dead volume ('+vol15.toFixed(2)+'x)';
  else if(oiNewShorts)longDQ='OI: shorts building';
  else if(inUpper)longDQ='price in upper third (late)';
  if(!longDQ){
    if(tBuy!=null&&tBuy>55)longS+=2;
    if(bullRev)longS+=2;
    if(bullDiv)longS+=1;
    if(vol15>0.7)longS+=1;
    if(oiDemand||fundNeg)longS+=1;
    if(rrLong>=2)longS+=1;
    if(inLower)longS+=1;
    if(voidAbove)longS+=1; // магнит-цель вверху
  }

  // ===== SHORT =====
  // Активный памп: OI растёт (новый спрос) + сильный приток объёма + цена в верхах.
  // Шортить ЭТО опасно (нож наоборот) — даже на высоком RSI. Ждать разворота.
  const activePump=oiDemand&&(vol4hAnomaly||d15.summary.lcType.includes('bullish marubozu'))&&d1.r6>=80;
  let shortS=0, shortDQ=null;
  const btcPumping=!isMetalOrStable&&a.btcCtx&&a.btcCtx.btcBullish&&a.btcCtx.change24!=null&&a.btcCtx.change24>2;
  if(absExtremeLow)shortDQ='RSI '+absExtremeLowTF+'≈0 — oversold extreme, wait for bounce';
  else if(absExtremeHigh)shortDQ='RSI '+absExtremeHighTF+'≈100 — vertical spike, wait for red candle';
  else if(btcPumping)shortDQ='BTC pumping (+'+a.btcCtx.change24.toFixed(1)+'%) — alt short risky, wait for BTC top';
  else if(activePump)shortDQ='active pump (OI rising, abnormal volume) — wait for reversal';
  else if(rsiLowExtreme)shortDQ='RSI '+rsiLowTF+'='+rsiLowVal.toFixed(0)+' oversold (extreme)';
  else if(tSell!=null&&tSell<40)shortDQ='taker buying (sell only '+tSell+'%)';
  else if(vol15<0.3)shortDQ='dead volume ('+vol15.toFixed(2)+'x)';
  else if(inLower)shortDQ='price in lower third (late)';
  if(!shortDQ){
    if(tSell!=null&&tSell>55)shortS+=2;
    if(bearRev)shortS+=2;
    if(bearDiv)shortS+=1;
    if(vol15>0.7)shortS+=1;
    if(oiNewShorts||fundPosHi)shortS+=1;
    if(rrShort>=2)shortS+=1;
    if(inUpper)shortS+=1;
    if(voidBelow)shortS+=1; // магнит-цель внизу
  }
  // R/R-причина для КАЖДОГО направления (для честного показа обеих сторон)
  const MIN_RR=1.5;
  if(!longDQ&&rrLong<MIN_RR)longDQ='no room up (R/R 1:'+rrLong.toFixed(1)+')';
  if(!shortDQ&&rrShort<MIN_RR)shortDQ='no room down (R/R 1:'+rrShort.toFixed(1)+')';

  // вердикт
  let dir,score,dq,rr;
  if(longS>=shortS){dir='LONG';score=longS;dq=longDQ;rr=rrLong;}
  else{dir='SHORT';score=shortS;dq=shortDQ;rr=rrShort;}
  const lite=a.takerDelta==null;
  const sigThreshold=lite?6:5;
  const checklistScore=a.score!=null?a.score:8; // чеклист входа (тренд/RSI/MACD/...)
  let verdict;
  if(dq)verdict='SKIP';
  else if(score>=sigThreshold)verdict=lite?'CHECK':'SIGNAL';
  else if(score>=3)verdict='WEAK';
  else verdict='SKIP';
  if(longDQ&&shortDQ)verdict='SKIP';
  // Чеклист и Signal Score не должны грубо противоречить: если чеклист слабый (≤4),
  // понижаем СИГНАЛ до СЛАБЫЙ (нужно подтверждение тренда старших ТФ).
  let downgradeNote=null;
  if(verdict==='SIGNAL'&&checklistScore<=4){verdict='WEAK';downgradeNote='checklist weak ('+checklistScore+'/8) — trend not confirmed';}
  const skipClass=classifySkip(dq);
  // watchDir — какое направление ИМЕЕТ СМЫСЛ отслеживать (для watchlist).
  // Для SIGNAL/WEAK это просто dir. Для SKIP выбираем «зреющую» сторону:
  // перегрет/RSI высокий/у потолка → ждём ШОРТ; перепродан/у дна → ждём ЛОНГ.
  let watchDir=dir, watchReason='';
  if(verdict==='SKIP'){
    const leanShort=(rsiHighExtreme||absExtremeHigh||inUpper||(d1h.r6!=null&&d1h.r6>=70)||bearRev);
    const leanLong=(rsiLowExtreme||absExtremeLow||inLower||(d1h.r6!=null&&d1h.r6<=30)||bullRev);
    if(leanShort&&!leanLong){watchDir='SHORT';watchReason='overheated — watching for top/reversal down';}
    else if(leanLong&&!leanShort){watchDir='LONG';watchReason='oversold — watching for bottom/bounce up';}
    else {watchDir=shortS>=longS?'SHORT':'LONG';watchReason='setup maturing — watching both sides';}
  } else {
    watchReason=dir==='SHORT'?'signal to short':'signal to long';
  }
  return {dir,score,verdict,dq,rr:rr.toFixed(1),longS,shortS,longDQ,shortDQ,lite,
    resAbove,supBelow,rsiHighTF,rsiLowTF,downgradeNote,checklistScore,voidAbove,voidBelow,skipClass,watchDir,watchReason};
}

function detectSession(){
  const utcHour=new Date().getUTCHours();const sessions=[];
  if(utcHour>=0&&utcHour<9)sessions.push('Asia');
  if(utcHour>=7&&utcHour<16)sessions.push('Europe');
  if(utcHour>=13&&utcHour<22)sessions.push('US');
  if(sessions.length===0)sessions.push('Dead zone (low liquidity)');
  const overlap=sessions.length>1;
  return{sessions,label:sessions.join(' + '),overlap,utcHour};
}

function distPct(a,b){return((a-b)/b*100);}

async function fetchKlines(sym,interval,limit){
  const url=`https://fapi.binance.com/fapi/v1/klines?symbol=${sym}&interval=${interval}&limit=${limit}`;
  const res=await fetch(url);if(!res.ok)throw new Error(`HTTP ${res.status} — check ticker`);
  const data=await res.json();if(!Array.isArray(data)||!data.length)throw new Error('empty');
  return data.map(k=>({open:parseFloat(k[1]),high:parseFloat(k[2]),low:parseFloat(k[3]),close:parseFloat(k[4]),vol:parseFloat(k[5]),qvol:parseFloat(k[7])}));
}

async function fetchTicker(sym){const r=await fetch(`https://fapi.binance.com/fapi/v1/ticker/24hr?symbol=${sym}`);return r.ok?r.json():null;}

async function fetchFunding(sym){const r=await fetch(`https://fapi.binance.com/fapi/v1/premiumIndex?symbol=${sym}`);return r.ok?r.json():null;}

async function fetchOIHistory(sym,period){try{const r=await fetch(`https://fapi.binance.com/futures/data/openInterestHist?symbol=${sym}&period=${period}&limit=8`);return r.ok?r.json():null;}catch{return null;}}

async function fetchLongShortRatio(sym,period){try{const r=await fetch(`https://fapi.binance.com/futures/data/topLongShortAccountRatio?symbol=${sym}&period=${period}&limit=2`);return r.ok?r.json():null;}catch{return null;}}

async function fetchAggTrades(sym,limit){try{const r=await fetch(`https://fapi.binance.com/fapi/v1/aggTrades?symbol=${sym}&limit=${limit||500}`);return r.ok?r.json():null;}catch{return null;}}

async function fetchBTCContext(){
  try{
    const [kl1h,kl4h,ticker]=await Promise.all([fetchKlines('BTCUSDT','1h',50),fetchKlines('BTCUSDT','4h',50),fetchTicker('BTCUSDT').catch(()=>null)]);
    if(!kl1h||!kl4h)return null;
    const calc=(candles)=>{const closes=candles.map(c=>c.close);const price=closes[closes.length-1];const r6=rsi(closes,6);const m7=sma(closes,7),m25=sma(closes,25);const trend=m7&&m25?(m7>m25&&price>m7?'bullish':m7<m25&&price<m7?'bearish':'sideways'):'sideways';return{price,r6,trend};};
    const h1=calc(kl1h),h4=calc(kl4h);const change24=ticker?parseFloat(ticker.priceChangePercent):null;
    const btcBearish=h1.trend==='bearish'&&h4.trend==='bearish';const btcBullish=h1.trend==='bullish'&&h4.trend==='bullish';const btcRsiExtreme=h1.r6!=null&&h1.r6<20;
    return{price:h1.price,change24,h1,h4,btcBearish,btcBullish,btcRsiExtreme};
  }catch{return null;}
}

async function fetchBTCContextCached(){
  const now=Date.now();
  if(_btcCache&&(now-_btcCacheTs)<60000)return _btcCache;
  const r=await fetchBTCContext();
  if(r){_btcCache=r;_btcCacheTs=now;}
  return r;
}

async function fetchAnalysis(sym,N,lite){
  N=N||20;const LIMIT=Math.max(250,N+150);
  const [kl15,kl1h,kl4h,kl1d,ticker,funding]=await Promise.all([
    fetchKlines(sym,'15m',LIMIT),fetchKlines(sym,'1h',LIMIT),fetchKlines(sym,'4h',LIMIT),fetchKlines(sym,'1d',LIMIT),
    fetchTicker(sym).catch(()=>null),fetchFunding(sym).catch(()=>null),
  ]);
  // Order-flow тянем ТОЛЬКО для детального анализа (не в сканере) — экономим запросы, избегаем 418
  let oi1h=null,lsr=null,aggTr=null,btcCtx=null;
  if(!lite){
    [oi1h,lsr,aggTr,btcCtx]=await Promise.all([
      fetchOIHistory(sym,'1h').catch(()=>null),fetchLongShortRatio(sym,'1h').catch(()=>null),fetchAggTrades(sym,1000).catch(()=>null),
      sym!=='BTCUSDT'?fetchBTCContextCached().catch(()=>null):Promise.resolve(null),
    ]);
  }
  const klines={'15m':kl15,'1h':kl1h,'4h':kl4h,'1d':kl1d};const tfData={};
  for(const tf of TFS){
    const candles=klines[tf.key];const closes=candles.map(c=>c.close);const vols=candles.map(c=>c.qvol);const last=candles[candles.length-1];const recent=candles.slice(-N);
    const vol50=vols.slice(-50);const avgVol=vol50.reduce((a,b)=>a+b,0)/vol50.length;const atr=calcATR(candles,14);const boll=calcBollinger(closes,20,2);
    const rsiVals=rsiSeries(closes,6);const div=detectDivergence(candles,rsiVals,30);const levels=getKeyLevels(candles.slice(-100),last.close);const macdVal=calcMACD(closes);
    const r6=rsi(closes,6);const ma7=sma(closes,7),ma25=sma(closes,25),ma99=sma(closes,99);const regime=detectRegime(candles,boll);const volZones=getVolumeZones(candles.slice(-50),last.close);const liqVoids=(tf.key==='4h'||tf.key==='1d')?detectLiquidityVoids(candles.slice(-60),last.close,atr):[];
    tfData[tf.key]={label:tf.label,price:last.close,ma7,ma25,ma99,r6,r12:rsi(closes,12),r24:rsi(closes,24),macd:macdVal,atr,atrPct:atr?atr/last.close*100:null,boll,div,levels,regime,volZones,liqVoids,hi50:Math.max(...candles.slice(-50).map(c=>c.high)),lo50:Math.min(...candles.slice(-50).map(c=>c.low)),vol:last.qvol,avgVol,volRatio:last.qvol/avgVol,recent,summary:candleSummary(recent),distMA7:ma7?distPct(last.close,ma7):null,distMA25:ma25?distPct(last.close,ma25):null,distMA99:ma99?distPct(last.close,ma99):null};
  }
  const session=detectSession();const price=tfData['15m'].price;const change24=ticker?parseFloat(ticker.priceChangePercent):null;const vol24=ticker?parseFloat(ticker.quoteVolume):null;
  const fundingRate=funding?parseFloat(funding.lastFundingRate)*100:null;const markPrice=funding?parseFloat(funding.markPrice):null;
  const d1=tfData['1d'],d4=tfData['4h'],d1h=tfData['1h'],d15=tfData['15m'];
  const trend1d=d1.ma7&&d1.price>d1.ma7&&d1.ma7>d1.ma25?'bullish':d1.ma7&&d1.price<d1.ma7&&d1.ma7<d1.ma25?'bearish':'sideways';
  const trend4h=d4.r6>50&&d4.macd&&d4.macd.hist>0?'bullish':d4.r6<50&&d4.macd&&d4.macd.hist<0?'bearish':'neutral';
  const aligns4h=trend1d!=='sideways'&&trend4h===trend1d;const volOk=d15.volRatio>0.8;
  const checks=[];
  checks.push({ok:trend1d!=='sideways',label:`1D Trend: ${trend1d}`,neutral:trend1d==='sideways'});
  checks.push({ok:aligns4h,label:`4H confirms: ${trend4h}`,neutral:trend4h==='neutral'});
  const rsiOk=d1h.r6>20&&d1h.r6<80;checks.push({ok:rsiOk,label:`RSI(6) 1H: ${fn(d1h.r6)} — ${rsiOk?'acceptable':'EXTREME ⚠'}`});
  checks.push({ok:volOk,label:`15M Volume: ${fn(d15.volRatio,2)}x avg — ${volOk?'normal':'low'}`});
  const macdOk=d1h.macd&&d1h.macd.hist!==null;checks.push({ok:macdOk,label:`MACD 1H: ${macdOk?(d1h.macd.hist>0?'positive':'negative'):'no data'}`,neutral:!macdOk});
  const divWarn=d1h.div.bearDiv||d1h.div.bullDiv;checks.push({ok:!divWarn,label:`Divergence 1H: ${d1h.div.bearDiv?'bearish ⚠':d1h.div.bullDiv?'bullish ↑':'none'}`});
  const bollOk=d1h.boll&&price>d1h.boll.lower&&price<d1h.boll.upper;checks.push({ok:bollOk,label:`Bollinger 1H: ${bollOk?'inside bands':'outside band ⚠'}`});
  const fundOk=fundingRate==null||Math.abs(fundingRate)<0.1;checks.push({ok:fundOk,label:`Funding: ${fundingRate!=null?((fundingRate>=0?'+':'')+fundingRate.toFixed(4)+'%'):'—'} ${fundOk?'normal':'EXTREME ⚠'}`});
  const score=checks.filter(c=>c.ok).length;
  const scoreLabel=score>=7?'STRONG SETUP — entry can be considered':score>=5?'MEDIUM SETUP — caution, reduce size':'WEAK SETUP — better to skip';
  const oiAnalysis=analyzeOI(oi1h,change24);const takerDelta=computeTakerDelta(aggTr);let lsRatio=null;
  if(lsr&&lsr.length){const latest=lsr[lsr.length-1];lsRatio={long:(parseFloat(latest.longAccount)*100).toFixed(0),short:(parseFloat(latest.shortAccount)*100).toFixed(0),ratio:parseFloat(latest.longShortRatio).toFixed(2)};}
  const liqZones=estimateLiqZones(price);
  const _a={sym,price,change24,vol24,fundingRate,markPrice,tfData,checks,score,scoreLabel,N,session,oiAnalysis,takerDelta,lsRatio,btcCtx,liqZones};
  _a.signal=computeSignalScore(_a);
  return _a;
}

async function fetchScanPoolSymbols(pool,limit){
  const res=await fetch('https://fapi.binance.com/fapi/v1/ticker/24hr');
  if(!res.ok)throw new Error(`HTTP ${res.status}`);
  let data=await res.json();data=data.filter(t=>t.symbol.endsWith('USDT'));
  const minVol=(CONFIG.minVolM||0)*1e6;
  if(minVol>0)data=data.filter(t=>parseFloat(t.quoteVolume)>=minVol);
  let sorted;
  if(pool==='gainers')sorted=data.sort((a,b)=>parseFloat(b.priceChangePercent)-parseFloat(a.priceChangePercent));
  else if(pool==='losers')sorted=data.sort((a,b)=>parseFloat(a.priceChangePercent)-parseFloat(b.priceChangePercent));
  else sorted=data.sort((a,b)=>parseFloat(b.quoteVolume)-parseFloat(a.quoteVolume));
  return sorted.slice(0,limit).map(t=>t.symbol);
}



// ====== Telegram ======
async function tg(text){
  if(!CONFIG.botToken||!CONFIG.chatId){console.log('[no telegram]\n'+text);return;}
  const url=`https://api.telegram.org/bot${CONFIG.botToken}/sendMessage`;
  try{
    const r=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({chat_id:CONFIG.chatId,text,parse_mode:'HTML',disable_web_page_preview:true})});
    if(!r.ok)console.error('TG',r.status,await r.text());
  }catch(e){console.error('TG fail',e.message);}
}

// ========== PUMP CONTINUATION ENGINE ==========
// Фаза 1: это сильный живой памп? (кандидат на continuation-watch)
function detectPump(a){
  if(!a||!a.tfData)return null;
  const d1h=a.tfData['1h'], d4h=a.tfData['4h'], d15=a.tfData['15m'];
  const change=a.change24;
  if(change==null||change<25)return null; // памп = от +25% за сутки
  // RSI экстремально высокий хотя бы на одном ТФ
  const rsiHot=[d15,d1h,d4h].some(d=>d&&d.r6!=null&&d.r6>=85);
  if(!rsiHot)return null;
  // OI растёт = деньги входят = памп живой (не выдохшийся)
  const oiAlive=a.oiAnalysis&&a.oiAnalysis.signal&&/New demand|rising together|shorts building/i.test(a.oiAnalysis.signal);
  // taker всё ещё покупает
  const takerBuy=a.takerDelta&&a.takerDelta.buyPct!=null&&parseFloat(a.takerDelta.buyPct)>=50;
  return {
    change, alive: !!(oiAlive||takerBuy),
    ma7_1h: d1h?d1h.ma7:null,
    oiSignal: a.oiAnalysis?a.oiAnalysis.signal:null,
    rsi1h: d1h?d1h.r6:null
  };
}

// Фаза 2: цена откатила — это пауза перед новой волной ИЛИ начало разворота?
// Возвращает {verdict:'continue'|'reversal'|'waiting', reasons:[...], score}
function assessPullback(a){
  if(!a||!a.tfData)return null;
  const d1h=a.tfData['1h'], d4h=a.tfData['4h'], d15=a.tfData['15m'];
  if(!d1h)return null;
  const price=a.price;
  const pos=[], neg=[];

  // 1) Откат вообще случился? (RSI остыл с экстрима)
  const rsiCooled=d1h.r6!=null&&d1h.r6<70;
  if(!rsiCooled)return {verdict:'waiting', reasons:['RSI 1h still '+(d1h.r6!=null?d1h.r6.toFixed(0):'?')+' — not pulled back yet'], score:0};

  // 2) Глубина отката: к MA7 хорошо, пробил MA25 плохо
  if(d1h.ma7&&price>=d1h.ma7*0.985)pos.push('holding above MA7 (shallow pullback)');
  else if(d1h.ma25&&price<d1h.ma25)neg.push('broke below MA25 (deep — trend weakening)');

  // 3) OI на откате: держится/растёт = пауза; рушится = разворот
  const oiSig=a.oiAnalysis&&a.oiAnalysis.signal?a.oiAnalysis.signal:'';
  if(/New demand|rising together|shorts building|stable/i.test(oiSig))pos.push('OI holding — money not fleeing');
  else if(/squeeze|capitulation|closing/i.test(oiSig))neg.push('OI dropping — money exiting (reversal risk)');

  // 4) Объём на откате: падает = здоровая пауза; растёт = паника
  if(d15&&d15.volRatio!=null){
    if(d15.volRatio<1.0)pos.push('volume fading on dip (healthy)');
    else if(d15.volRatio>2.0)neg.push('volume rising on dip (panic selling)');
  }

  // 5) Taker на откате: всё ещё покупают = хорошо; резкий sell = плохо
  if(a.takerDelta&&a.takerDelta.sellPct!=null){
    const sell=parseFloat(a.takerDelta.sellPct);
    if(sell>=65)neg.push('aggressive selling (taker '+sell+'% sell)');
    else if(sell<=50)pos.push('buyers still active');
  }

  // 6) Bearish дивергенция = разворот подтверждается
  if(d1h.div&&d1h.div.bearDiv)neg.push('bearish divergence 1h (reversal signal)');
  if(d4h&&d4h.div&&d4h.div.bearDiv)neg.push('bearish divergence 4h (reversal signal)');

  // 7) Свеча отката: hammer/нижний хвост = выкупают (хорошо); marubozu вниз = плохо
  const lc=d15&&d15.summary?d15.summary.lcType:'';
  if(/hammer|bullish/i.test(lc))pos.push('dip being bought (bullish candle)');
  else if(/bearish marubozu/i.test(lc))neg.push('strong selling candle');

  const score=pos.length-neg.length;
  let verdict;
  // разворот если есть тяжёлые медвежьи признаки или баланс отрицательный
  const hardReversal=neg.some(n=>/OI dropping|bearish divergence 4h|broke below MA25/.test(n));
  if(hardReversal||score<=-2)verdict='reversal';
  else if(score>=2)verdict='continue';
  else verdict='waiting';
  return {verdict, reasons:[...pos.map(p=>'+ '+p),...neg.map(n=>'- '+n)], score, pos, neg};
}

// ========== DUMP CONTINUATION ENGINE (зеркало пампа) ==========
// Фаза 1: сильный живой дамп вниз? (кандидат на short-continuation watch)
function detectDump(a){
  if(!a||!a.tfData)return null;
  const d1h=a.tfData['1h'], d4h=a.tfData['4h'], d15=a.tfData['15m'];
  const change=a.change24;
  if(change==null||change>-25)return null; // дамп = от -25% за сутки
  // RSI экстремально низкий хотя бы на одном ТФ
  const rsiCold=[d15,d1h,d4h].some(d=>d&&d.r6!=null&&d.r6<=15);
  if(!rsiCold)return null;
  // OI растёт при падении = новые шорты входят = дамп живой
  const oiAlive=a.oiAnalysis&&a.oiAnalysis.signal&&/shorts building|New demand|rising together/i.test(a.oiAnalysis.signal);
  const takerSell=a.takerDelta&&a.takerDelta.sellPct!=null&&parseFloat(a.takerDelta.sellPct)>=50;
  return {
    change, alive: !!(oiAlive||takerSell),
    ma7_1h: d1h?d1h.ma7:null,
    oiSignal: a.oiAnalysis?a.oiAnalysis.signal:null,
    rsi1h: d1h?d1h.r6:null
  };
}

// Фаза 2: цена отскочила — пауза перед новой волной вниз ИЛИ разворот вверх?
function assessBounce(a){
  if(!a||!a.tfData)return null;
  const d1h=a.tfData['1h'], d4h=a.tfData['4h'], d15=a.tfData['15m'];
  if(!d1h)return null;
  const price=a.price;
  const pos=[], neg=[]; // pos = шорт продолжается, neg = разворот вверх (не шортить)

  // 1) Отскок вообще случился? (RSI поднялся с экстрима)
  const rsiBounced=d1h.r6!=null&&d1h.r6>30;
  if(!rsiBounced)return {verdict:'waiting', reasons:['RSI 1h still '+(d1h.r6!=null?d1h.r6.toFixed(0):'?')+' — not bounced yet'], score:0};

  // 2) Сила отскока: ниже MA7 = слабый (шорт ок); пробил MA25 вверх = сильный (разворот)
  if(d1h.ma7&&price<=d1h.ma7*1.015)pos.push('still below MA7 (weak bounce)');
  else if(d1h.ma25&&price>d1h.ma25)neg.push('broke above MA25 (strong bounce — reversal up)');

  // 3) OI: растёт = новые шорты (продолжение); падает = short squeeze (разворот вверх)
  const oiSig=a.oiAnalysis&&a.oiAnalysis.signal?a.oiAnalysis.signal:'';
  if(/shorts building|rising together|stable/i.test(oiSig))pos.push('OI rising — new shorts (down continues)');
  else if(/squeeze|capitulation|closing|shorts closing/i.test(oiSig))neg.push('OI dropping — short squeeze (reversal up)');

  // 4) Объём на отскоке: падает = слабый отскок (шорт ок); растёт = реальные покупки
  if(d15&&d15.volRatio!=null){
    if(d15.volRatio<1.0)pos.push('volume fading on bounce (weak)');
    else if(d15.volRatio>2.0)neg.push('volume surging on bounce (real buying)');
  }

  // 5) Taker: продают = шорт продолжается; покупают = разворот
  if(a.takerDelta&&a.takerDelta.buyPct!=null){
    const buy=parseFloat(a.takerDelta.buyPct);
    if(buy>=65)neg.push('aggressive buying (taker '+buy+'% buy)');
    else if(buy<=50)pos.push('sellers still active');
  }

  // 6) Bullish дивергенция = разворот вверх подтверждается
  if(d1h.div&&d1h.div.bullDiv)neg.push('bullish divergence 1h (reversal signal)');
  if(d4h&&d4h.div&&d4h.div.bullDiv)neg.push('bullish divergence 4h (reversal signal)');

  // 7) Свеча отскока: shooting star/верхний хвост = продают (шорт ок); bull marubozu = покупают
  const lc=d15&&d15.summary?d15.summary.lcType:'';
  if(/shooting star|bearish/i.test(lc))pos.push('bounce being sold (bearish candle)');
  else if(/bullish marubozu|hammer/i.test(lc))neg.push('strong buying candle');

  // 8) RSI был экстремально низким (<8) → высокий риск отскока, осторожнее с шортом
  if(d1h.r6!=null&&a.tfData['4h']&&a.tfData['4h'].r6!=null&&a.tfData['4h'].r6<10)neg.push('RSI 4h was extreme low — bounce risk high');

  const score=pos.length-neg.length;
  let verdict;
  const hardReversal=neg.some(n=>/OI dropping|bullish divergence 4h|broke above MA25/.test(n));
  if(hardReversal||score<=-2)verdict='reversal';
  else if(score>=2)verdict='continue';
  else verdict='waiting';
  return {verdict, reasons:[...pos.map(p=>'+ '+p),...neg.map(n=>'- '+n)], score, pos, neg};
}

function buildTradePlan(a, sig){
  // a = полный анализ (с tfData), sig = сигнал. Возвращает {entry,stop,tp1,tp2,rr} или null.
  if(!a||!sig||(sig.dir!=='LONG'&&sig.dir!=='SHORT'))return null;
  const price=a.price;
  const atr=(a.tfData&&a.tfData['1h']&&a.tfData['1h'].atr)?a.tfData['1h'].atr:null;
  if(!atr||!price)return null;
  const isLong=sig.dir==='LONG';
  // стоп = 1.5 ATR против входа
  const stop=isLong?price-1.5*atr:price+1.5*atr;
  // тейки: TP1 = ближайший уровень если есть и в нужную сторону, иначе 2 ATR; TP2 = 3.5 ATR или след. уровень
  let tp1,tp2;
  const res=sig.resAbove, sup=sig.supBelow;
  if(isLong){
    tp1=(res&&res>price)?res:price+2*atr;
    tp2=price+3.5*atr;
    if(res&&res>tp1)tp2=Math.max(tp2,res); // если уровень дальше — дотянуть
  }else{
    tp1=(sup&&sup<price)?sup:price-2*atr;
    tp2=price-3.5*atr;
    if(sup&&sup<tp1)tp2=Math.min(tp2,sup);
  }
  // чуть НЕ доводить тейк до точного уровня (MM разворачивают раньше) — отступ 0.1 ATR
  if(isLong){tp1-=0.1*atr;tp2-=0.1*atr;}else{tp1+=0.1*atr;tp2+=0.1*atr;}
  const risk=Math.abs(price-stop);
  const reward=Math.abs(tp1-price);
  const rr=risk>0?(reward/risk):0;
  return {entry:price,stop,tp1,tp2,rr};
}
function pct(from,to,isLong){const d=(to-from)/from*100;return (d>=0?'+':'')+d.toFixed(1)+'%';}
function fmtAlert(r){
  // если есть полный анализ с order flow — используем его сигнал (точнее), иначе lite
  const a=r.full||null;
  const s=(r.fullSig)||r.sig;
  const dirIcon=s.dir==='SHORT'?'🔻':'🔺';
  const chg=(r.change24>=0?'+':'')+r.change24.toFixed(2)+'%';
  // verdict из полного анализа может отличаться от lite (order flow подтвердил/зарубил)
  let verdictLine=`${s.verdict} ${s.dir} ${s.score}/8`;
  if(a&&r.fullSig&&r.sig&&r.fullSig.verdict!==r.sig.verdict){
    verdictLine+=` <i>(lite: ${r.sig.verdict})</i>`;
  }
  let m=`${dirIcon} <b>${r.sym.replace('USDT','')}</b> — ${verdictLine}\n`;
  m+=`Price <b>${fmtPriceSmart(r.price)}</b> · 24h ${chg} · R/R 1:${s.rr}\n`;
  if(s.resAbove&&s.dir==='LONG')m+=`🎯 target ↑ ${fmtPriceSmart(s.resAbove)}\n`;
  if(s.supBelow&&s.dir==='SHORT')m+=`🎯 target ↓ ${fmtPriceSmart(s.supBelow)}\n`;
  // ORDER FLOW блок (только если дотянули)
  if(a){
    const of=[];
    if(a.oiAnalysis&&a.oiAnalysis.signal)of.push('OI: '+a.oiAnalysis.signal);
    if(a.takerDelta&&a.takerDelta.buyPct!=null)of.push(`taker ${a.takerDelta.buyPct}%B/${a.takerDelta.sellPct}%S`);
    if(a.lsRatio)of.push(`L/S ${a.lsRatio.long}/${a.lsRatio.short}`);
    if(a.btcCtx&&a.btcCtx.change24!=null)of.push(`BTC ${a.btcCtx.change24>=0?'+':''}${a.btcCtx.change24.toFixed(1)}%`);
    if(of.length)m+='📊 '+of.join(' · ')+'\n';
    // если order flow ЗАРУБИЛ сигнал — предупреждение
    if(r.fullSig&&r.fullSig.verdict==='SKIP'&&r.fullSig.skipClass){
      m+=`⚠️ order flow: ${r.fullSig.skipClass.label} — ${r.fullSig.dq||'check before entry'}\n`;
    }
  }
  // ТОРГОВЫЙ ПЛАН — только если вердикт не SKIP (есть смысл входить)
  if(a && s && s.verdict!=='SKIP' && (s.dir==='LONG'||s.dir==='SHORT')){
    const plan=buildTradePlan(a,s);
    if(plan){
      const isLong=s.dir==='LONG';const ar='→';
      m+=`\n<b>PLAN ${s.dir}</b>\n`;
      m+=`Entry: ${fmtPriceSmart(plan.entry)}\n`;
      m+=`Stop: ${fmtPriceSmart(plan.stop)} (${pct(plan.entry,plan.stop,isLong)})\n`;
      m+=`TP1: ${fmtPriceSmart(plan.tp1)} (${pct(plan.entry,plan.tp1,isLong)}) ${ar} 50%\n`;
      m+=`TP2: ${fmtPriceSmart(plan.tp2)} (${pct(plan.entry,plan.tp2,isLong)}) ${ar} 50%\n`;
      m+=`R/R 1:${plan.rr.toFixed(1)}\n`;
    }
  }
  m+=`vol $${(r.qvol/1e6).toFixed(1)}M`;
  return m;
}

function fmtDumpWatch(sym, dc, dump){
  let m=`👀 <b>${sym.replace('USDT','')}</b> — DUMP WATCH (${dc.change24.toFixed(0)}% 24h)\n`;
  m+=`Дамп живой${dump.oiSignal?' · '+dump.oiSignal:''}\n`;
  m+=`RSI 1h ${dump.rsi1h!=null?dump.rsi1h.toFixed(0):'?'} — не шорти дно\n`;
  if(dump.ma7_1h)m+=`⏳ Жду отскока к MA7 ~${fmtPriceSmart(dump.ma7_1h)} с RSI>30.\n`;
  m+=`Перепроверю качество отскока когда случится.`;
  return m;
}
function fmtBounceEntry(sym, a, bnc){
  const sig=a.signal;
  const d1h=a.tfData&&a.tfData['1h'];
  const price=a.price;
  const atr=d1h?d1h.atr:null;
  // continuation-шорт: стоп НАД отскоком (MA25 или 1 ATR — что ближе)
  let plan=null;
  if(atr&&price){
    let stop;
    if(d1h.ma25&&d1h.ma25>price&&(d1h.ma25-price)<1.2*atr)stop=d1h.ma25+0.2*atr;
    else stop=price+1.0*atr;
    const supBelow=sig?sig.supBelow:null;
    const tp1=(supBelow&&supBelow<price)?supBelow+0.1*atr:price-2*atr;
    const tp2=price-3.5*atr;
    const risk=stop-price, reward=price-tp1;
    plan={entry:price,stop,tp1,tp2,rr:risk>0?reward/risk:0};
  }
  let m=`✅ <b>${sym.replace('USDT','')}</b> — BOUNCE ENTRY (continuation SHORT)\n`;
  m+=`Отскок проверен — это пауза, не разворот:\n`;
  m+=bnc.pos.slice(0,3).map(p=>'  + '+p).join('\n')+'\n';
  if(plan){
    m+=`\n<b>PLAN SHORT</b>\n`;
    m+=`Entry: ${fmtPriceSmart(plan.entry)}\n`;
    m+=`Stop: ${fmtPriceSmart(plan.stop)} (${pct(plan.entry,plan.stop,false)})\n`;
    m+=`TP1: ${fmtPriceSmart(plan.tp1)} (${pct(plan.entry,plan.tp1,false)}) → 50%\n`;
    m+=`TP2: ${fmtPriceSmart(plan.tp2)} (${pct(plan.entry,plan.tp2,false)}) → 50%\n`;
    m+=`R/R 1:${plan.rr.toFixed(1)} · reduced size (continuation trade)`;
  }
  return m;
}
function fmtDumpReversal(sym, a, bnc){
  let m=`🛑 <b>${sym.replace('USDT','')}</b> — DUMP OVER (отскок = разворот вверх)\n`;
  m+=`Падение похоже завершено — НЕ шортить:\n`;
  m+=bnc.neg.slice(0,3).map(n=>'  - '+n).join('\n');
  m+=`\nСнял с отслеживания.`;
  return m;
}
function fmtPumpWatch(sym, pc, pump){
  let m=`👀 <b>${sym.replace('USDT','')}</b> — PUMP WATCH (+${pc.change24.toFixed(0)}% 24h)\n`;
  m+=`Памп живой${pump.oiSignal?' · '+pump.oiSignal:''}\n`;
  m+=`RSI 1h ${pump.rsi1h!=null?pump.rsi1h.toFixed(0):'?'} — не лонгуй вершину\n`;
  if(pump.ma7_1h)m+=`⏳ Жду отката к MA7 ~${fmtPriceSmart(pump.ma7_1h)} с остыванием RSI<70.\n`;
  m+=`Перепроверю качество отката когда случится.`;
  return m;
}
function fmtPullbackEntry(sym, a, pull){
  const sig=a.signal;
  const d1h=a.tfData&&a.tfData['1h'];
  const price=a.price;
  const atr=d1h?d1h.atr:null;
  // continuation-вход: стоп ПОД откатом (MA25 или 1 ATR — что ближе к цене), не 1.5 ATR.
  // Так R/R адекватный для входа на откате.
  let plan=null;
  if(atr&&price){
    let stop;
    if(d1h.ma25&&d1h.ma25<price&&(price-d1h.ma25)<1.2*atr)stop=d1h.ma25-0.2*atr; // под MA25 если близко
    else stop=price-1.0*atr; // иначе 1 ATR
    const resAbove=sig?sig.resAbove:null;
    const tp1=(resAbove&&resAbove>price)?resAbove-0.1*atr:price+2*atr;
    const tp2=price+3.5*atr;
    const risk=price-stop, reward=tp1-price;
    plan={entry:price,stop,tp1,tp2,rr:risk>0?reward/risk:0};
  }
  let m=`✅ <b>${sym.replace('USDT','')}</b> — PULLBACK ENTRY (continuation LONG)\n`;
  m+=`Откат проверен — это пауза, не разворот:\n`;
  m+=pull.pos.slice(0,3).map(p=>'  + '+p).join('\n')+'\n';
  if(plan){
    m+=`\n<b>PLAN LONG</b>\n`;
    m+=`Entry: ${fmtPriceSmart(plan.entry)}\n`;
    m+=`Stop: ${fmtPriceSmart(plan.stop)} (${pct(plan.entry,plan.stop,true)})\n`;
    m+=`TP1: ${fmtPriceSmart(plan.tp1)} (${pct(plan.entry,plan.tp1,true)}) → 50%\n`;
    m+=`TP2: ${fmtPriceSmart(plan.tp2)} (${pct(plan.entry,plan.tp2,true)}) → 50%\n`;
    m+=`R/R 1:${plan.rr.toFixed(1)} · reduced size (continuation trade)`;
  }
  return m;
}
function fmtPumpReversal(sym, a, pull){
  let m=`🛑 <b>${sym.replace('USDT','')}</b> — PUMP OVER (откат = разворот)\n`;
  m+=`Движение вверх похоже завершено — НЕ входить в лонг:\n`;
  m+=pull.neg.slice(0,3).map(n=>'  - '+n).join('\n');
  m+=`\nСнял с отслеживания.`;
  return m;
}
async function runScan(){
  let syms;
  try{ syms=await fetchScanPoolSymbols(CONFIG.pool,CONFIG.limit); }
  catch(e){ await tg('⚠️ Bot: pool fetch failed — '+e.message); return; }

  const hits=[];          // обычные сигналы
  const pumpCands=[];     // кандидаты-пампы (+25%, RSI горячий) — проверим отдельно
  const dumpCands=[];     // кандидаты-дампы (-25%, RSI холодный)
  for(const sym of syms){
    try{
      const a=await fetchAnalysis(sym,50,true);
      const sig=a.signal;if(!sig)continue;
      const pass=sig.score>=CONFIG.threshold &&
        (CONFIG.onlySignal?(sig.verdict==='SIGNAL'):(sig.verdict==='SIGNAL'||sig.verdict==='CHECK'));
      if(pass)hits.push({sym,price:a.price,change24:a.change24,qvol:a.vol24||0,sig});
      // памп-кандидат: сильный рост + горячий RSI (OI проверим при дотяжке)
      const d1h=a.tfData&&a.tfData['1h'], d4h=a.tfData&&a.tfData['4h'], d15=a.tfData&&a.tfData['15m'];
      const hotR=[d15,d1h,d4h].some(d=>d&&d.r6!=null&&d.r6>=80);
      if(a.change24!=null&&a.change24>=25&&hotR){
        pumpCands.push({sym,price:a.price,change24:a.change24,qvol:a.vol24||0});
      }
      const coldR=[d15,d1h,d4h].some(d=>d&&d.r6!=null&&d.r6<=20);
      if(a.change24!=null&&a.change24<=-25&&coldR){
        dumpCands.push({sym,price:a.price,change24:a.change24,qvol:a.vol24||0});
      }
    }catch(e){}
    await sleep(110);
  }

  // ===== состояние из KV =====
  let prev=[];                 // обычные сигналы прошлого скана (де-дуп)
  let pumpWatch={};            // отслеживаемые пампы
  let dumpWatch={};            // отслеживаемые дампы
  try{ const st=JSON.parse(fs.readFileSync('.bot_state.json','utf8')); prev=st.lastSyms||[]; pumpWatch=st.pumpWatch||{}; dumpWatch=st.dumpWatch||{}; }catch(e){}

  const msgs=[];

  // ===== 1) ОБЫЧНЫЕ СИГНАЛЫ (с дотяжкой order flow + план) =====
  hits.sort((a,b)=>b.sig.score-a.sig.score);
  const nowSyms=hits.map(h=>h.sym);
  const fresh=hits.filter(h=>!prev.includes(h.sym));
  for(const h of fresh){
    try{
      const full=await fetchAnalysis(h.sym,50,false);
      msgs.push(fmtAlert({...h, full, fullSig:full.signal}));
    }catch(e){ msgs.push(fmtAlert({...h, full:null, fullSig:null})); }
    await sleep(180);
  }

  // ===== 2) PUMP CONTINUATION ENGINE =====
  // 2a. Новые живые пампы → начать отслеживать + уведомить «следи, жди откат»
  for(const pc of pumpCands){
    try{
      const full=await fetchAnalysis(pc.sym,50,false); // нужен OI/taker
      const pump=detectPump(full);
      if(pump&&pump.alive){
        const ex=pumpWatch[pc.sym];
        if(!ex){
          pumpWatch[pc.sym]={since:Date.now(),peakChange:pc.change24,notifiedPump:true,notifiedEntry:false};
          msgs.push(fmtPumpWatch(pc.sym, pc, pump));
        }else{
          ex.peakChange=Math.max(ex.peakChange||0, pc.change24); // обновить пик
        }
      }
    }catch(e){}
    await sleep(180);
  }

  // 2b. Уже отслеживаемые пампы → проверить откат (пауза vs разворот)
  for(const sym of Object.keys(pumpWatch)){
    const st=pumpWatch[sym];
    // протух (3 часа) — забыть
    if(Date.now()-st.since>3*60*60*1000){ delete pumpWatch[sym]; continue; }
    if(st.notifiedEntry)continue; // уже дали вход — не повторяем
    try{
      const full=await fetchAnalysis(sym,50,false);
      const pull=assessPullback(full);
      if(!pull)continue;
      if(pull.verdict==='continue'){
        msgs.push(fmtPullbackEntry(sym, full, pull));
        st.notifiedEntry=true;
      }else if(pull.verdict==='reversal'){
        msgs.push(fmtPumpReversal(sym, full, pull));
        delete pumpWatch[sym]; // движение завершено — снять с слежки
      }
      // waiting → молчим, ждём дальше
    }catch(e){}
    await sleep(180);
  }

  // ===== 3) DUMP CONTINUATION ENGINE (зеркало) =====
  // 3a. Новые живые дампы → отслеживать + уведомить «следи, жди отскок»
  for(const dc of dumpCands){
    try{
      const full=await fetchAnalysis(dc.sym,50,false);
      const dump=detectDump(full);
      if(dump&&dump.alive){
        const ex=dumpWatch[dc.sym];
        if(!ex){
          dumpWatch[dc.sym]={since:Date.now(),troughChange:dc.change24,notifiedDump:true,notifiedEntry:false};
          msgs.push(fmtDumpWatch(dc.sym, dc, dump));
        }else{
          ex.troughChange=Math.min(ex.troughChange||0, dc.change24);
        }
      }
    }catch(e){}
    await sleep(180);
  }
  // 3b. Отслеживаемые дампы → проверить отскок (пауза vs разворот вверх)
  for(const sym of Object.keys(dumpWatch)){
    const st=dumpWatch[sym];
    if(Date.now()-st.since>3*60*60*1000){ delete dumpWatch[sym]; continue; }
    if(st.notifiedEntry)continue;
    try{
      const full=await fetchAnalysis(sym,50,false);
      const bnc=assessBounce(full);
      if(!bnc)continue;
      if(bnc.verdict==='continue'){
        msgs.push(fmtBounceEntry(sym, full, bnc));
        st.notifiedEntry=true;
      }else if(bnc.verdict==='reversal'){
        msgs.push(fmtDumpReversal(sym, full, bnc));
        delete dumpWatch[sym];
      }
    }catch(e){}
    await sleep(180);
  }

  // ===== отправка =====
  if(msgs.length){
    const head=`🎯 <b>TA Terminal</b> · ${new Date().toUTCString().slice(17,22)} UTC`;
    await tg( head+'\n\n'+msgs.join('\n\n━━━━━\n\n'));
    console.log('Sent',msgs.length,'blocks');
  }else{console.log('Nothing new');}

  // сохранить состояние в файл
  try{ fs.writeFileSync('.bot_state.json',JSON.stringify({lastSyms:nowSyms,pumpWatch,dumpWatch,ts:Date.now()})); }catch(e){}
}

// ====== entry ======
runScan().catch(e=>{console.error('FATAL',e);process.exit(1);});
