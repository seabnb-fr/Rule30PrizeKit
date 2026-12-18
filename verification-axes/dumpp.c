/* Diagonals mod p of the canonical ANF lift of an elementary rule (seed 1 at origin, background 0).
   Usage: dumpp RULE p SIDE N T   -> N+1 lines of T digits (D_m(t), m = 0..N)   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){int rule=atoi(argv[1]),p=atoi(argv[2]);char side=argv[3][0];int N=atoi(argv[4]);long T=atol(argv[5]);
 int f2[8];for(int k=0;k<8;k++)f2[k]=(rule>>k)&1;           /* index 4l+2c+r */
 int a[8];for(int S=0;S<8;S++){int s=0;for(int U=0;U<8;U++)if((U&S)==U)s^=f2[U];a[S]=s;} /* ANF coefficient of monomial S (bits l=4,c=2,r=1) */
 int*lut=malloc(sizeof(int)*p*p*p);
 for(int l=0;l<p;l++)for(int c=0;c<p;c++)for(int r=0;r<p;r++){long v=0;for(int S=0;S<8;S++)if(a[S]){long m=1;if(S&4)m*=l;if(S&2)m*=c;if(S&1)m*=r;v+=m;}lut[(l*p+c)*p+r]=v%p;}
 uint8_t*bg=malloc(T),*A=malloc(T),*B=malloc(T),*C=malloc(T);bg[0]=0;for(long t=1;t<T;t++)bg[t]=lut[(bg[t-1]*p+bg[t-1])*p+bg[t-1]];
 memcpy(A,bg,T);memcpy(B,bg,T);
 for(int n=0;n<=N;n++){C[0]=(n==0);
  if(side=='L')for(long t=1;t<T;t++)C[t]=lut[(A[t-1]*p+B[t-1])*p+C[t-1]];
  else for(long t=1;t<T;t++)C[t]=lut[(C[t-1]*p+B[t-1])*p+A[t-1]];
  for(long t=0;t<T;t++)putchar('0'+C[t]);putchar('\n');uint8_t*tmp=A;A=B;B=C;C=tmp;}
 return 0;}
