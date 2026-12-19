// Exact necessary-condition filter for boundary cases
// (proof/boundary-exclusion.md §0-1: filter lemma + 18 cases).
// C = outsiders of a reduced safe A' with |A'|=q+2, same h; |C|=h+1.
// Necessary: Sigma(C) avoids [2h+1,2q-2h-1]; 2m notin Sigma(C);
// |Sigma(C) cap [m,m+q]|<=h; |Sigma(C) cap [1,2q-1]|<=2h.
// Zero survivors => no safe A, |A|>=q+2, with this (m,h) (any w).
// Survivors are NOT examples. Node cap => UNRESOLVED.
#include <bits/stdc++.h>
using namespace std;
const int W=6; // 384 bits > 2*133
struct Bits{ uint64_t w[W]={}; };
int m,q,h,S;
vector<int> elems;
Bits Imask,Zmask,Nmask;
long long nodes=0, cap=4000000000LL;
long long survivors=0;
bool capped=false;
vector<int> cur;
vector<vector<int>> kept;
static inline Bits shiftOr(const Bits& a,int x){
  Bits r=a; int ws=x/64, bs=x%64;
  for(int i=W-1;i>=0;--i){
    uint64_t v=0;
    if(i-ws>=0){ v=a.w[i-ws]<<bs; if(bs&&i-ws-1>=0) v|=a.w[i-ws-1]>>(64-bs); }
    r.w[i]|=v;
  }
  return r;
}
static inline bool anyAnd(const Bits& a,const Bits& b){ for(int i=0;i<W;i++) if(a.w[i]&b.w[i]) return true; return false; }
static inline int popAnd(const Bits& a,const Bits& b){ int s=0; for(int i=0;i<W;i++) s+=__builtin_popcountll(a.w[i]&b.w[i]); return s; }
void dfs(int start,int chosen,const Bits& sigma){
  if(capped) return;
  ++nodes; if(nodes>cap){capped=true;return;}
  if(chosen==S){ ++survivors; if((int)kept.size()<5) kept.push_back(cur); return; }
  int n=elems.size();
  for(int i=start;i<n;i++){
    if(chosen+(n-i)<S) break;
    int x=elems[i];
    Bits ns=shiftOr(sigma,x);
    if(anyAnd(ns,Imask)) continue;
    if((ns.w[(2*m)/64]>>((2*m)%64))&1ULL) continue;
    if(popAnd(ns,Zmask)>h) continue;
    if(popAnd(ns,Nmask)>2*h) continue;
    cur.push_back(x); dfs(i+1,chosen+1,ns); cur.pop_back();
    if(capped) return;
  }
}
int main(int argc,char**argv){
  auto parse = [](const char* s, long long& out) {
    char* end=nullptr;
    errno=0;
    out=strtoll(s,&end,10);
    return !errno && end!=s && *end=='\0';
  };
  long long M,H;
  if(argc<3 || argc>4 || !parse(argv[1],M) || !parse(argv[2],H)
     || M<1 || M>191 || H<0 || H>191 || 2*H>=(M+2)/3 || (argc==4 && (!parse(argv[3],cap) || cap<1))){
    fputs("usage: boundary_filter m h [positive_cap]; require m in [1,191] and 0 <= 2h < q\n",stderr);
    return 2;
  }
  m=(int)M; h=(int)H; q=(m+2)/3; int c=m-q; S=h+1;
  int lo=2*h+1, hi=2*q-2*h-1;
  for(int x=1;x<c;x++) if(x<lo||x>hi) elems.push_back(x);
  auto setbit=[&](Bits& b,int t){ b.w[t/64]|=1ULL<<(t%64); };
  for(int t=lo;t<=hi;t++) setbit(Imask,t);
  for(int t=m;t<=m+q;t++) setbit(Zmask,t);
  for(int t=1;t<=2*q-1;t++) setbit(Nmask,t);
  Bits sigma; sigma.w[0]=1;
  auto t0=chrono::steady_clock::now();
  dfs(0,0,sigma);
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("m=%d q=%d r=%d h=%d e=%d nodes=%lld survivors=%lld capped=%d time=%.2fs %s\n",
    m,q,3*q-m,h,5*h-2*q,nodes,survivors,(int)capped,sec,
    capped?"UNRESOLVED(node cap)":(survivors==0?"ZERO => (m,h) impossible":"SURVIVORS need completion check"));
  for(auto&k:kept){ printf("  C="); for(int x:k) printf("%d ",x); printf("\n"); }
  if(capped) return 3;
  return survivors ? 1 : 0;
}
