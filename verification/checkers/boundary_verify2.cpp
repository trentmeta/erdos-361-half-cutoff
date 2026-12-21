// Independent second implementation: include/exclude recursion over
// DESCENDING candidates, sigma as std::bitset<384>. Same necessary
// conditions (logic in ../../proof/boundary-exclusion.md §0-1),
// different traversal/state code
// from filter.cpp (choose-next ascending, manual uint64 words).
#include <bits/stdc++.h>
using namespace std;
int m,q,h,S; vector<int> el;
bitset<384> Im,Zm,Nm;
long long nodes=0,surv=0,cap=4000000000LL;
bool capped=false;
void dfs(int idx,int chosen,bitset<384> sig){
  if(capped) return;
  ++nodes; if(nodes>cap){capped=true;return;}
  if(chosen==S){ ++surv; return; }
  if(idx>=(int)el.size() || chosen+((int)el.size()-idx)<S) return;
  int x=el[idx];
  bitset<384> ns=sig|(sig<<x);
  if(!(ns&Im).any() && !ns[2*m] && (int)(ns&Zm).count()<=h && (int)(ns&Nm).count()<=2*h)
    dfs(idx+1,chosen+1,ns);
  if(capped) return;
  dfs(idx+1,chosen,sig);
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
    fputs("usage: boundary_verify2 m h [positive_cap]; require m in [1,191] and 0 <= 2h < q\n",stderr);
    return 2;
  }
  m=(int)M; h=(int)H; q=(m+2)/3; int c=m-q; S=h+1;
  int lo=2*h+1,hi=2*q-2*h-1;
  for(int x=c-1;x>=1;--x) if(x<lo||x>hi) el.push_back(x);
  for(int t=lo;t<=hi;t++) Im[t]=1;
  for(int t=m;t<=m+q;t++) Zm[t]=1;
  for(int t=1;t<2*q;t++) Nm[t]=1;
  bitset<384> sig; sig[0]=1;
  auto t0=chrono::steady_clock::now(); dfs(0,0,sig);
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("m=%d h=%d nodes=%lld survivors=%lld capped=%d time=%.2fs %s\n",
    m,h,nodes,surv,(int)capped,sec,
    capped?"UNRESOLVED(node cap)":(surv==0?"ZERO => (m,h) impossible":"SURVIVORS need completion check"));
  if(capped) return 3;
  return surv ? 1 : 0;
}
