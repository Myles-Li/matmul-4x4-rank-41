# The kernel of radial evaluation

Use [the 38-label setup](../pencil/radial.md) over $\mathbb C$, writing $J$ for the four-dimensional row space of physical inputs $B\in K\otimes J$. Thus $L=\langle A,N\rangle^\perp\subset\operatorname{Hom}(K,O)$ and

$$
W D_M V(B)=MB\qquad(M\in L).
$$

Here $V$ is injective and $D_M$ is the diagonal of the first reads. Take $n=12$, and write $Q=\mathbb C^{38}/\operatorname{im}V$.

## 1. Paired rows as linear maps

For general $y\in K^*$, put

$$
Y=\ker y,\quad P_y=\langle Ay,Ny\rangle^\perp\subset O,\qquad
 U_y=\{\lambda:D_{a y}\lambda\in\operatorname{im}V\quad(a\in P_y)\}.
$$

Choose a general basis $x,p$ of $P_y$ and let $X=xy,\ X'=py$. Each $\lambda\in U_y$ gives unique matrices

$$
D_X\lambda=V(B_x),\qquad D_{X'}\lambda=V(B_p).
$$

Commuting the diagonals and decoding gives $x yB_p=p yB_x$. Both matrices thus have columns in $Y$. These are precisely the paired inputs in the radial setup, parametrized by their normalized words. Denote by $E_y\subset J\oplus J$ the span of their paired rows

$$
(bB_x,bB_p),\qquad \lambda\in U_y,\quad b\in Y^* .
$$

The dimensions of $U_y,E_y$ are $f,e$.

There is a well-defined linear map

$$
F_y:O\otimes E_y\longrightarrow Q,\qquad
     F_y\big(a\otimes(bB_x,bB_p)\big)=[D_M\lambda],
                         \qquad M\in L,\quad M|_Y=a b .
$$

Indeed any such restriction can be lifted, since the two anchor equations can be adjusted independently using matrices $t y$ by independence of $Ay,Ny$. Commuting the diagonals gives

$$
(WD_X D_M\lambda,WD_{X'}D_M\lambda)
                         =(a\otimes bB_x,\ a\otimes bB_p).
$$

The common kernel of $WD_X,WD_{X'}$ is $V(Y\otimes J)$, by inclusion and dimension $n=12$. Thus the sum of any representatives associated to a vanishing sum in $O\otimes E_y$ is physical. More generally, a sum represents the zero class precisely when its two outputs are $x\otimes h,p\otimes h$ for the same $h\in J$. In one direction take $h=yB$ for the physical word $V(B)$. In the other, subtract $V(B)$ for any $yB=h$ and use the common kernel. We obtain

$$
\ker F_y
        =\big\{x\otimes(h,0)+p\otimes(0,h):
                              (h,0),(0,h)\in E_y\big\}.             \tag{1}
$$

In particular the kernel is contained in $P_y\otimes E_y$ and every nonzero member has tensor rank two.

Consequently $E_y$ embeds in $\operatorname{Hom}(O,Q)$ as the space $\mathscr E_y$ of maps $a\mapsto F_y(a\otimes e')$ for $e'\in E_y$. Every nonzero such map is injective on $O$. This copy is independent of the radial basis, since the contractions

$$
A_b:U_y\longrightarrow\mathscr E_y,\qquad
           (A_b\lambda)(a)=[D_M\lambda],\quad M|_Y=a b
                                                                    \tag{2}
$$

are intrinsic and their images together span it. They correspond to $\lambda\mapsto(bB_x,bB_p)$ in the chosen basis. For $f=e=4$ a general contraction is an isomorphism by [General planes at twelve simultaneous dimensions §5](../pencil/planes38.md). This statement uses the proper quartic there and makes no assumption on the span of the $U_y$'s.
