// Theorem 15 for k = 4: all nonempty sum-free S in F_2^4, all vertex sets A, all sizes (1/2 + j/16)*16.
// Prints the largest value over S of min_A e(A) + e(A^c), and the formula 256*max{1/32 + 3*delta/16, delta/2}.
#include <stdio.h>
int main(void){ static unsigned char pc[65536]; static int e[65536];
  for(int i=1;i<65536;i++) pc[i]=pc[i>>1]+(i&1);
  int best[17]={0},cnt=0,ok=1;
  for(int S=2;S<65536;S+=2){ int nb[16],sf=1;
    for(int v=0;v<16;v++){ nb[v]=0; for(int c=1;c<16;c++) if(S>>c&1) nb[v]|=1<<(v^c); }
    for(int c=1;c<16&&sf;c++) if((S>>c&1)&&(nb[c]&S)) sf=0;
    if(!sf) continue;
    cnt++;
    int P[17]; for(int i=0;i<17;i++) P[i]=1<<20; e[0]=0;
    for(int A=1;A<65536;A++){ int v=__builtin_ctz(A); e[A]=e[A&(A-1)]+pc[nb[v]&A]; }
    for(int A=0;A<65536;A++){ int a=pc[A]; if(a>=8&&e[A]+e[65535^A]<P[a]) P[a]=e[A]+e[65535^A]; }
    for(int a=8;a<17;a++) if(P[a]>best[a]) best[a]=P[a]; }
  printf("nonempty sum-free sets: %d\n",cnt);
  for(int j=0;j<=8;j++){ int f=8+3*j>8*j?8+3*j:8*j; ok&=best[8+j]==f; printf("delta=%d/16: max %d, formula %d\n",j,best[8+j],f); }
  puts(ok?"ALL OK":"MISMATCH"); return !ok; }
