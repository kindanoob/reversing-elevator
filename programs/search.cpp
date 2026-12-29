// Exact minimum by breadth-first search.  People leave as soon as they reach their floor
// (leaving later never helps, because leaving only frees a place).
// Compile with GCC:  g++ -O2 -o search search.cpp      Run:  ./search FLOORS CAPACITY
#include <bits/stdc++.h>
using namespace std;typedef long long ll;
int main(int c,char**v){if(c<3||atoi(v[1])<2||atoi(v[2])<1){puts("usage: search FLOORS CAPACITY (at least 2 floors, 1 place)");return 1;}
 int n=atoi(v[1]),k=atoi(v[2]);vector<int>id(n,-1);int m=0;for(int i=0;i<n;i++)if(2*i+1!=n)id[i]=m++;
 vector<ll>p(m+1,1);for(int i=0;i<m;i++)p[i+1]=p[i]*3;
 vector<uint64_t>seen((p[m]*n+63)/64);vector<ll>cur{0},nx;seen[0]=1;int ans=-1;
 auto push=[&](ll z,vector<ll>&w){if(!(seen[z>>6]>>(z&63)&1)){seen[z>>6]|=1ull<<(z&63);w.push_back(z);}};
 for(int d=0;ans<0;d++){nx.clear();for(size_t q=0;q<cur.size();q++){ll st=cur[q];int f=st%n;ll s=st/n;if(s==p[m]-1){ans=d;break;}
  int i=id[f],o=id[n-1-f];if(o>=0&&s/p[o]%3==1){push((s+p[o])*n+f,cur);continue;}
  if(i>=0&&s/p[i]%3==0){int L=0;for(int j=0;j<m;j++)L+=s/p[j]%3==1;if(L<k)push((s+p[i])*n+f,cur);}
  if(f)push(s*n+f-1,nx);if(f<n-1)push(s*n+f+1,nx);}cur.swap(nx);}
 int Q=(n-2)/(2*k),r=n/2-Q*k;int F=2*(Q+1)*(n-1-Q*k)+(Q?(Q-1)*k+min(k,2*r):0);
 printf("n=%d c=%d true %d formula %d %s\n",n,k,ans,F,ans==F?"ok":"BAD");}
