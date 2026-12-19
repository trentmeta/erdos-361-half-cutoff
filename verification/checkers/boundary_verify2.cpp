// Independent second implementation: include/exclude recursion over
// DESCENDING candidates, sigma as std::bitset<384>. Same necessary
// conditions (logic in ../../proof/boundary-exclusion.md §0-1),
// different traversal/state code
// from filter.cpp (choose-next ascending, manual uint64 words).
#include <bits/stdc++.h>
using namespace std;
int m,q,h,S; vector<int> el;
bitset<384> Im,Zm,Nm;
long long nodes=0,surv=0;
void dfs(int idx,int chosen,bitset<384> sig){
  ++nodes;
  if(chosen==S){ ++surv; return; }
  if(idx>=(int)el.size() || chosen+((int)el.size()-idx)<S) return;
  int x=el[idx];
  bitset<384> ns=sig|(sig<<x);
  if(!(ns&Im).any() && !ns[2*m] && (int)(ns&Zm).count()<=h && (int)(ns&Nm).count()<=2*h)
    dfs(idx+1,chosen+1,ns);
  dfs(idx+1,chosen,sig);
}
int main(int argc,char**argv){
  m=atoi(argv[1]); h=atoi(argv[2]); q=(m+2)/3; int c=m-q; S=h+1;
  int lo=2*h+1,hi=2*q-2*h-1;
  for(int x=c-1;x>=1;--x) if(x<lo||x>hi) el.push_back(x);
  for(int t=lo;t<=hi;t++) Im[t]=1;
  for(int t=m;t<=m+q;t++) Zm[t]=1;
  for(int t=1;t<2*q;t++) Nm[t]=1;
  bitset<384> sig; sig[0]=1;
  auto t0=chrono::steady_clock::now(); dfs(0,0,sig);
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("m=%d h=%d nodes=%lld survivors=%lld time=%.2fs\n",m,h,nodes,surv,sec);
}
