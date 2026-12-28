# 从带标记的多面体下界到移动松弛的上界

这是一份待独立复核的数学证明稿。下文区分现有 Lean 模块和仍须证明的引理。本文没有把后者加入 Lean 的假设或公理。

## 1. 结论、符号与量词

用 \(n\ge3\) 表示实际空间维数，\(1+ns>0\)。对每个有内点的多面体 \(P\)、任意 \(p'\in P\) 和任意有内点的凸体 \(B\)，用 \(V_\partial(P,p';h_B)\) 表示以 \(P-p'\) 为基体、面速度为 \(h_B\) 的有限价格，即 **BCQ.value** 作用于 **BCL.bill**。记

\[
 C=\sup_{P,p',B:\ Q_P(h_B)>0}
 \frac{V_\partial(P,p';h_B)}{2|P|\sqrt{Q_P(h_B)}}.
\]

只取多面体 \(B\) 也够，下文用到的实际试探体都是多面体。约定将零加入取上确界的集合。归一化混合体积的约定为

\[
 M_A(f)=\frac{V(A[n-1],f)}{|A|},\qquad
 [f,g]_A=\frac{V(A[n-2],f,g)}{|A|},\qquad
 Q_A(f,g)=M_A(f)M_A(g)-[f,g]_A .
\]

\(Q_A(f)=Q_A(f,f)\)。在这个记号下 \(Q_A(h_B)=\text{OQ.Q}(A,A,B)\)，因为 \(Q_A(h_A,\cdot)=0\)。平移项也在核中。**BCWDistance.lean** 的 **BCW.global** 给出 \(C\le L_-\)，连同 **Levels.tex** 第 5 节的有限性可取 \(C<\infty\)。

目标是对 **Boundary.tex** 第 4 节、**Levels.tex** 第 1 节所提取的每组数据证明

\[
 \boxed{\mathcal J_p(K,F)\le 2C\sqrt{E_K(F)}} . \tag{1}
\]

其中 \(|K|=1\)，极坐标原点在内部，\(p\in K\) 任意，\(E_K\) 是 **Normals.tex** “Sharp relaxation for two bodies” 一节允许基体移动的松弛。证明不要求接触法向只有有限多个。更强地，若 \(E>0\) 且 \(\mathcal J_p>0\)，可以在下面给出的同一列真实标记多面体 \(P_j,p_j\) 上取一列多面体 \(B_j\)，使其比值的下极限至少为 \(\mathcal J_p/(2\sqrt E)\)。

**依赖**。上界提取和能量预算来自 **Levels.tex** 第 1、5 节。固定法向价格、标量最大值唯一性见 **Boundary.tex** 第 2、3 节。这里使用 Lean 的符号 \(c\)，等于该文平衡参数的相反数。面积扰动的思路见 **HPCompact.tex** “Perturbing the area measure as a dual test”，下文改用负号和有限多面体变分，且另证所需的二阶估计。分层逼近参考 **HigherPeak.tex** “Preserving zero-support measure”，下文使用径向耦合。截断使用 **Prisms.tex** “A truncation bound for general support differences” 和 **BBC.truncate**。

## 2. 从能量恢复列构造两种标记

由 **OR.attain**、**OR.recovery** 在中点取多面体 \(A_j\to K\) 和支撑函数差 \(g_j\)，使

\[
 Q_{A_j}(g_j)\to E,\qquad
 G_j(\omega):=g_j(\ell_{j,\omega})\to F(\omega)\quad\text{于 }L^2(d\sigma).
 \tag{2}
\]

其中 \(\ell_j=\nu_j/h_{A_j}(\nu_j)\) 是正则径向点处支撑值为一的协向量，\(\nu_j\) 为单位外法向。支撑函数按正一阶齐次延拓。混合体积和脊能量的识别用 **OQ.identify** 及恢复列的共同扇结构。可同时将 \(A_j,g_j\) 乘 \(|A_j|^{-1/n}\)，不改变两项，故取 \(|A_j|=1\)。固定 \(0<r<R\) 使 \(r\mathbb B\subset A_j\subset R\mathbb B\)。记 \(h_j=h_{A_j}\)，\(S_j\) 为其表面积测度。对多面体以下恒等式只是逐个面作锥体积分

\[
 \int f(\nu)\,h_j(\nu)\,dS_j(\nu)
 =\int f(\nu_j(\omega))\rho_j(\omega)^n\,d\sigma(\omega).       \tag{3}
\]

因此 \(G_j=g_j(\nu_j)/h_j(\nu_j)\)。极限体只需要径向表达式。由支撑协向量的几乎处处收敛和半径的一致收敛，可选正数 \(\epsilon_j\downarrow0\) 足够慢，令
\(\sigma\{|\ell_j(p)-\ell(p)|>\epsilon_j/2\}\to0\)。
定义人工标记和真实标记

\[
 \chi_j(\nu)=1_{\{\nu\cdot p/h_j(\nu)\ge 1-\epsilon_j\}},\qquad
 p_j=(1+\epsilon_j)p,\qquad P_j=\operatorname{conv}(A_j\cup\{p_j\}).
\]

在同一径向球面上，\(\chi_j(\nu_j)\to1_{\{\ell(p)=1\}}\) 依测度收敛。对于 \(P_j\)，令 \(\ell'_j\) 是相应协向量，真实标记为 \(\chi'_j=1_{\{\ell'_j(p_j)=1\}}\)。非接触点上 \(\ell'_j(p_j)\to\ell(p)<1\)。在接触点且上述误差不超过 \(\epsilon_j/2\) 时，
\(\ell_j(p_j)\ge(1+\epsilon_j)(1-\epsilon_j/2)>1\)。若 \(\ell'_j(p_j)<1\)，相应支撑面完全落在 \(A_j\) 上，沿该射线两体端点相同，在两体同时正则处协向量也相同，矛盾。故 \(\chi'_j\) 具有同一依测度极限。所有 \(j\) 的非正则例外集取可数并即足够。即使 \(p=0\) 此论证也成立，此时接触为空。

只在 \(A_j\) 上使用 (2) 的能量。下文不主张 \(Q_{P_j}(g_j)\to E\)，也不把人工标记多面体当作真实恢复模型。

## 3. 固定价格参数和转移配对

写 \(p_c,p_c^*\) 为普通和降维价格，固定 \(-1<c<1\)。在标记 \(\chi\) 下写

\[
 \Phi_{c,\chi}(z)=p_{-c}z_+
       +\big((1-\chi)p_c+\chi p_c^*\big)z_- .
\]

以内部原点为中心，面速度 \(g\) 在 \(A_j\) 上的固定参数费用为

\[
 I_j(g,c)=\inf_{\beta,x}\int
 \Phi_{c,\chi_j(\nu)}(g(\nu)-\beta h_j(\nu)-x\cdot\nu)\,dS_j(\nu).
 \tag{4}
\]

定义 \(I'_j\) 时使用 \(P_j,\chi'_j\)。由于 \(h_{P_j-p_j}=h_{P_j}-p_j\cdot\nu\)，将 \(x\) 平移 \(\beta p_j\) 可将内部坐标与真实标记坐标相互转化，故 \(I'_j(g,c)\le V_\partial(P_j,p_j;g)\)。人工标记只替换负侧价格，平衡条件仍用原 \(h_j\)。

若 \(\mathcal J_p=0\) 则 (1) 成立。否则可以固定一个 \(c\) 使极限体上的 (4) 等于 \(\mathcal J_p\)。证明如下。把 **Boundary.tex** 第 3 节给出的空间最优参数记作 \(z_0=(\beta_0,x_0)\)，相应标量最优值点为 \(c\)。正总费用保证该点唯一。记极限积分为 \(H(d,z)\)。价格在闭区间连续且端点为零，见 **BCE.price_limits** 和降维公式。若有 \(z_1\) 使 \(H(c,z_1)<H(c,z_0)\)，令 \(z_\theta=(1-\theta)z_0+\theta z_1\)，取 \(H(\cdot,z_\theta)\) 的最大点 \(d_\theta\)。连续性、紧性与唯一性给出 \(d_\theta\to c\)。由对 \(z\) 的凸性

\[
 H(d_\theta,z_\theta)\le H(d_\theta,z_0)+
 \theta[H(d_\theta,z_1)-H(d_\theta,z_0)]<\mathcal J_p
\]

对足够小的正 \(\theta\) 成立，矛盾。

在固定 \(c\) 下有两项收敛

\[
 I_j(g_j,c)\to\mathcal J_p,\qquad
 I_j(h_{B_j},c)-I'_j(h_{B_j},c)\to0                    \tag{5}
\]

第二项对任意包含于共同有界球中的凸体列 \(B_j\) 成立，因费用平移不变，也适用于直径一致有界的列。为证明它，将 (3) 代入 (4)，被积项变成 \(\rho_j^n\Phi_{c,\chi_j}(G_j-\beta-\ell_j(x))\)。在参数有界集上，(2)、价格的统一 Lipschitz 性、标记依测度收敛以及共同半径界给出一致收敛。对支撑试探 \(B_j\)，沿任意 Hausdorff 收敛子列，其两种归一化支撑值均收敛到同一个 \(h_B(\ell)\)，用 Blaschke 选列。极小化参数确实一致有界，因为三个系数严格正，而
\(\int|\beta+\ell_j(x)|\rho_j^n d\sigma\)
在单位参数球面上一致有正下界。用 (3) 可直接验证：积分至少 \(n|\beta|\)，因为 \(\int\nu\,dS_j=0\)，又由投影公式和共同内球，\(\int|\nu\cdot x|\,dS_j\ge c_r|x|\)，三角不等式即得。对 \(P_j\) 使用 \(|P_j|\to1\)。这些论证也说明第二项对直径有界的全部 \(B_j\) 一致成立。

由有限维分离得到每个 \(j\) 的面系数 \(\alpha_j\)，满足

\[
 \begin{aligned}
 &-\big((1-\chi_j)p_c+\chi_j p_c^*\big)\le\alpha_j\le p_{-c},\\
 &\int\nu\alpha_j\,dS_j=0,\quad
 \int h_j\alpha_j\,dS_j=0,\quad
 \int g_j\alpha_j\,dS_j=I_j(g_j,c).
 \end{aligned}                                                  \tag{6}
\]

具体做法是对仿射残差空间上的次线性费用作 Hahn–Banach 支撑。作用在单个坐标正负基向量上得区间，在平移和伸缩方向任意倍数上得平衡。**BDYBase.lean**、**BDYResult.lean** 中的 **BDY.dual**、**BDY.bound_inf** 和 **BDY.abs_bound** 已形式化此步，复用 **BCL.support**、**BCL.coefficients** 和 **BCL.balances**，把价格掩码与残差伸缩向量分开传入。令 \(M=\max(p_{-c},p_c,p_c^*)\)。于是对任意同样直径有界的列，

\[
 \int h_{B_j}\alpha_j\,dS_j
 \le I_j(h_{B_j},c)\le V_\partial(P_j,p_j;h_{B_j})+o_j(1).       \tag{7}
\]

这里没有对 \(g_j\) 的法向导数作一致估计，也不需要将 \(\alpha_j\) 直接搬运到新面或对新面作平衡修正。

## 4. 离散面积扰动与混合测度估计

本节固定任一单位体积多面体 \(A\) 和其面系数 \(\alpha\)，满足 (6) 的两条平衡以及 \(|\alpha|\le M\)。令 \(h=h_A\)，\(r\mathbb B\subset A\subset R\mathbb B\)。所有常数除特别说明仅依赖于 \(n,r,R,M\)。取 \(0<\tau\) 且 \(\tau M\le1/2\)。构造多面体 \(B=B_\tau\) 满足

\[
                  S_B=(1-\tau\alpha)S_A .                       \tag{8}
\]

负号保证后面用于下界的是正的支撑函数 \(h_B\)。下面给出 (8) 的有限维证明，以免额外假设一般 Minkowski 问题的逆映射连续性。

设 \(A\) 的面法向为互异单位向量 \(\nu_i\)，面面积为 \(m_i\)，令 \(\mu_i=(1-\tau\alpha_i)m_i>0\)。在单位体积凸体 \(D\) 上极小化 \(L(D)=\sum_i\mu_i h_D(\nu_i)\)。由于 \(\sum_i\mu_i\nu_i=0\)，可平移使 \(0\in D\)。由投影公式 \(L(D)\ge(1-\tau M)c_r\operatorname{diam}D\)，极小元存在。记最小值 \(L\)。Minkowski 一阶不等式与试探体 \(A\) 给出
\(n(1-\tau M)\le L\le n\)。
极小元等于其在所有 \(\nu_i\) 支撑半空间的交，否则交体严格增加体积，归一化后减小费用。

将极小元中第 \(i\) 条约束的偏移增加 \(t\)，得 \(D_i(t)\)。即使该行冗余，在零处体积导数也是原截面的 \((n-1)\) 维面积 \(s_i\)。用 Fubini 对去掉该行的交体沿 \(\nu_i\) 切片即可。靠近原高度的切片有共同有界支撑，因为将该行向外移动一个固定小量后交体仍有界。其余非平行行的等号集在切片内是零测集，反平行行因有内点而严格，故由支配收敛两侧面积连续。由于 \(D_i(t)\) 的实际支撑数至多为各行偏移，

\[
             L |D_i(t)|^{1/n}\le L+\mu_i t
\]

对两侧小 \(t\) 成立。比较导数得 \(s_i=n\mu_i/L>0\)。故 \(B=(L/n)^{1/(n-1)}D\) 满足 (8)。同一有界性论证给出所有此类 \(B\) 的统一直径界。

置 \(b=|B|\)、\(m=M_A(h_B)\)、\(a=m-b\)。由面积平衡及一次混合体积公式

\[
 \begin{gathered}
 V(B[n-1],A)=1,\qquad (1-\tau M)^{n/(n-1)}\le b\le1,\qquad
 m\ge b^{1/n}\ge b,\\
 \int h_B\alpha\,dS_A= n a/\tau,\qquad
 m\le b/(1-\tau M)\le 2 .                                    \tag{9}
 \end{gathered}
\]

最后一式在 \(0\in B\) 的平移下由 (8) 得到。由于 \(b\) 一致远离零，\(1-b\le C_1 a\) 及 \(|m-1|\le C_2a\)。此外 \(a=O(\tau)\)。由紧性与 Minkowski 一阶不等式的等号情形，

\[
  \omega(\tau):=\sup_{A,\alpha}\inf_z d_H(B+z,A)\longrightarrow0.   \tag{10}
\]

事实上，若不然可使两体沿同一反例子列收敛。极限体体积都是一，混合一阶体积为一，所以互为平移。以下始终给 \(B\) 选择最佳平移，令 \(D_\tau=(h_B-h)/\tau\)，则 \(\tau\|D_\tau\|_\infty\le\omega(\tau)\)，且由 (6)、(9) 得 \(a/\tau=O(\omega(\tau))\)。这里 \(\|\cdot\|_\infty\) 指单位法向球面上的范数。

### 4.1. 用面切片代替一般混合面积的 AM–GM

令 \(\mu\) 为有限测度 \((n-1)^{-1}\partial_t S_{A+tB}|_{0+}\)。对所有 \(t>0\) 法向扇为固定的共同细分，面法向集有限。每个法向 \(\nu\) 处的面为 \(A^\nu+tB^\nu\)，面积是 \(t\) 的多项式，常数项为 \(A^\nu\) 的面积。因而

\[
 \int f\,d\mu = n[f,h_B]_A,\qquad
 \mu\ge (1-\tau\alpha)^{1/(n-1)} S_A .                         \tag{11}
\]

第一式从一次混合体积公式逐项求导，适用于支撑函数差。第二式在旧法向 \(\nu_i\) 上用 \((n-1)\) 维 Brunn–Minkowski 不等式于对应面，再取右导数。这里两个面需先平移到共同的线性超平面。新法向处面积常数项为零，面积非负，故右导数非负。此处只需要有限集合上的测度，无须一般曲率测度的密度理论。

写 \(q_0=1/(n-1)\)，\(R_\tau=\mu-(1-q_0\tau\alpha)S_A\)。在 \(|\tau\alpha|\le1/2\) 上 Taylor 余项一致受控，故
\[
 (R_\tau)_-\le C_3\tau^2S_A,\qquad
 \int h\,dR_\tau=n(m-1),\qquad
 \|R_\tau\|_{\rm TV}\le C_4(a+\tau^2).
\]
最后一式利用了 \(h\ge r\)、\(\int h\,dS_A=n\)，并对正负部求和。总变差在这里是有符号测度的全变差质量。

由 (11) 和 \(M_A(D_\tau)=(m-1)/\tau\)，对每个支撑函数差 \(f\) 精确地有
\[
 n(n-1)Q_A(f,D_\tau)
 =\int f\alpha\,dS_A+\frac{n-1}{\tau}
       \left[n(m-1)M_A(f)-\int f\,dR_\tau\right].
\]
从而
\[
 \left|n(n-1)Q_A(f,D_\tau)-\int f\alpha\,dS_A\right|
 \le C_5\|f\|_\infty(a/\tau+\tau).                             \tag{12}
\]
此处 \(n(n-1)\) 由一次混合体积中 \(n\) 和面面积导数中 \(n-1\) 相乘而来。注意 (8) 的负号正好给出右侧配对的正号。

### 4.2. 零能量分母单独处理

对任一固定多面体 \(A\) 和任一满足两条平衡的有界 \(\alpha\)，若 \(Q_A(f)=0\)，则由半正定性及 Cauchy–Schwarz，\(Q_A(f,D_\tau)=0\)。在 (12) 中固定 \(f\)，用 \(a/\tau=O(\omega(\tau))\) 得

\[
                       \int f\alpha\,dS_A=0 .                  \tag{13}
\]

此证明独立于常数 \(C\)，没有用下文的二阶估计。一般体积的多面体先同比缩放到单位体积，平移到内部坐标，不影响配对是否为零或核条件。对 \(P,p'\) 的真实标记问题，**BCQ.dual** 的最优系数满足所需平衡，支撑数由 \(P-p'\) 换为内部坐标相差线性项。因此若 \(Q_P(h_B)=0\)，有 \(V_\partial(P,p';h_B)=0\)。这允许后面写出无例外的乘积不等式，无需用零作除数。

## 5. 选取尺度、闭合二阶估计

对 \(A=A_j,\alpha=\alpha_j\) 实施 (8)，暂记 \(B=B_{j,\tau}\)。由 (5) 和 (7)，以及混合体积的连续性，存在一个与 \(\tau\) 无关、趋于零的非负数列 \(e_j\)，对所有这些 \(B\) 同时有

\[
 \int h_B\alpha_j\,dS_j\le V_\partial(P_j,p_j;h_B)+e_j,\qquad
 |Q_{P_j}(h_B)-Q_{A_j}(h_B)|\le e_j.                            \tag{14}
\]

第二式可用共同直径界、平移不变性与 Blaschke 选列反证。所有可能的 \(B\) 体积有正下界。无须选择连续依赖 \(\tau\) 的面积问题解。取 \(\tau_j\to0+\) 充分慢使 \(e_j=o(\tau_j^2)\)，例如最终取 \(\max(e_j^{1/3},1/j)\)。这一步也可用固定 \(\tau\) 先令 \(j\to\infty\) 的二重极限替代。此后只使用 \(B_j=B_{j,\tau_j}\)，记 \(Q_j=Q_{A_j}\)、\(D_j=(h_{B_j}-h_j)/\tau_j\) 及
\[
 R_j=\frac{V_\partial(P_j,p_j;h_{B_j})}
             {2|P_j|\sqrt{Q_{P_j}(h_{B_j})}} ,
\]
零分母时定义 \(R_j=0\)。由 (13) 及常数定义，\(0\le R_j\le C\) 且分子总等于 \(2|P_j|R_j\sqrt{Q_{P_j}(h_{B_j})}\)。

### 5.1. 配对自测和单个标量二次不等式

令 \(s_j=a_j/\tau_j^2\)、\(d_j=\sqrt{Q_j(D_j)}\) 及 \(H_j=2|P_j|R_j\)。注意 \(s_j\ge0\)、\(d_j\ge0\)，且 \(H_j\) 有界。由 (9)、(14) 及 \(\sqrt{x+y}\le\sqrt x+\sqrt y\) 得
\[
 n s_j\le H_j d_j+\eta_j,\qquad
 \eta_j=H_j\sqrt{e_j}/\tau_j+e_j/\tau_j=o(1).
 \tag{15}
\]
现在直接在 (12) 中代入 \(f=D_j\)。由 (6)、(9)、(10) 得
\[
 \left|n(n-1)d_j^2-ns_j\right|
 \le \delta_j(1+s_j),\qquad \delta_j=C_5\omega(\tau_j)\to0 .
 \tag{16}
\]
这里没有提前假设 \(s_j\) 有界。用 (15) 代入 (16) 上侧，
\[
 n(n-1)d_j^2\le (1+\delta_j/n)(H_jd_j+\eta_j)+\delta_j .
\]
左侧固定正二次项，右侧系数一致有界且至多一次，故 \(d_j=O(1)\)。回代 (15) 得 \(s_j=O(1)\)，即 \(a_j=O(\tau_j^2)\)，从而 (16) 的误差确实趋零。这里用到混合体积二次型的半正定性，不需要高阶 Alexandrov–Fenchel、插值或 Reilly 型估计。

### 5.2. 取回首项常数

若取实现 \(\liminf R_j=R_*\) 的子列，再取 \(d_j\to d\) 的子列，则由上面的二次不等式，\(n(n-1)d^2\le2R_*d\)。无论 \(d\) 是否为零，皆有
\[
                         n(n-1)d\le2R_* .                      \tag{17}
\]
注意这里使用的试探速度一直是正的 \(h_{B_j}\)，毋须证明任意带符号速度可由独立移动面实现。若把 (8) 写成 \(1+\tau\alpha\)，配对符号将反转，而标记价格不对称，不能把符号差略去。

## 6. 对恢复速度截断及结论

固定 \(k>0\) 并截断
\(f_{j,k}=\max(-kh_j,\min(g_j,kh_j))\)。这是支撑函数差，且 \(\|f_{j,k}\|_\infty\le kR\)。由 (3)，

\[
 T_{j,k}=M_{A_j}((|g_j|-kh_j)_+)
 =\frac1n\int \rho_j^n (|G_j|-k)_+\,d\sigma
 \ \longrightarrow\
 T_k=\frac1n\int \rho_K^n(|F|-k)_+\,d\sigma .
\]

\(kT_k\to0\)，因为 \(k(|F|-k)_+\le |F|^2 1_{\{|F|>k\}}\) 且 \(F\in L^2\)。又 \(M_{A_j}(g_j)\) 一致有界。记一个上界为 \(M_0\)，即 \(|M_{A_j}(g_j)|\le M_0\)。由 **BBC.truncate**、**BBC.first_integral** 及 (6) 得

\[
 \begin{aligned}
 Q_j(f_{j,k})&\le Q_j(g_j)+2(k+M_0+T_{j,k})T_{j,k},\\
 \left|\int (g_j-f_{j,k})\alpha_j\,dS_j\right|&\le nM T_{j,k}.
 \end{aligned}
\]

在 (12) 中代入 \(f=f_{j,k}\)，余项为 \(O(k\tau_j)\)。用 \(Q_j\) 的 Cauchy–Schwarz 及 (5)，沿 (17) 所用子列先令 \(j\to\infty\)，得

\[
 \mathcal J_p
 \le nM T_k+n(n-1)d\sqrt{E+2(k+M_0+T_k)T_k}.
\]

再令 \(k\to\infty\)，由 (17) 有 \(\mathcal J_p\le2R_*\sqrt E\le2C\sqrt E\)。这证明 (1)，并给出 \(E>0,\mathcal J_p>0\) 时上述真实模型序列的下极限结论。若 \(E=0\) 即得 \(\mathcal J_p=0\)，无须假设比值有定义。整个论证只对由 (2) 控制的法向速度提出结论。任意不受能量约束的空间位置速度并不在定理假设内。

**对全局系数的条件性推论**。一旦上述桥接完成独立验证，**Levels.tex** 的预算和 **BCW.global** 给出
\[
 L_+\le \lambda\mathcal J_p/2
 \le C\lambda\sqrt E\le C\le L_-\le L_+.
\]
这识别了变分常数，也要求临界提取的能量预算和比较误差均饱和。它本身没有给出显式数值、所有极值体的结构或固定面数上界。在没有完成桥接的 Lean 证明前，不应把此链当作已形式化事实。

## 7. 复核清单及 Lean 缺口

1. **体积和法向归一化。** (2) 用归一化协向量，(6) 用单位法向和欧氏面面积。转换必须包含 \(h_j\) 和 \(\rho_j^n\) 的权重。**BCW.Facets** 允许任意行归一化。若直接在 Lean 中做，可取行 \(\ell_i\) 满足 \(h_A(\ell_i)=1\)，面权即为式 (3) 的锥体权重，此时离散面积问题中每行的支撑和面质量也须作相反比例变换。不要混用两种权重。

2. **标记与空间漂移分离。** 人工标记没有共同的真实峰点。第 3 节必须使用两个不同参数，掩码只进入负价格，原来的 \(h_j\) 才进入伸缩方向。不能把人工标记直接传给 **BCW.global** 或将所有标记行的真实支撑数改为零。两个优化值通过同一径向坐标和有界漂移传递。平坦接触面上一条法向对应一个极限迹值，连续锥面上的不同法向允许不同值，恢复列内的近邻法向也不必有一致振荡模。

3. **离散面积问题。** 需要任意有限法向集的体积固定极小元、冗余行的双侧体积导数和面面积识别。**NNGradient.lean** 的现有梯度要求每行是实际面，不能直接用于尚未证明活跃性的极小元。第 4 节切片法给出了补足这一点的独立方案。互异单位法向和有内点必须在使用切片支配收敛前验证。

4. **混合面积原子。** (11) 需要证明 \(A+tB\) 的有限共同细分、原子面积的多项式性以及一次体积导数与面质量的相容。也可将 (11) 的证明改写为对所有非负支撑函数差的有限差分不等式。不能把新产生的面全部忽略，只有先证明它们产生非负余量才能使用旧面的下界。第 5 节先用自测建立一个标量二次不等式，所以不需要单独证明 \(Q_A(h_B)\le C_na\)。第 8 节另给一份交叉验证。

5. **零分母和紧性。** (10) 需定量或非定量的 Minkowski 一阶等号结论。可由 Brunn–Minkowski 体积半径凹性先得中点等号，再用既有定量稳定性。第 4.2 节排除零分母时的正费用，没有使用 (15)，所以避免循环。真实模型中若要求速度体包含零，可平移 \(B_j\) 满足该条件。所有配对和价格都对这种平移不变。

6. **极限次序。** \(A_j,g_j\) 先由移动松弛选出，再定缓慢消失的掩码阈值，取固定内点价格参数，得到两层配对误差。必须在选 \(\tau_j\) 前用共同直径界取得 (14) 的统一误差。截断高度 \(k\) 最后趋于无穷。既不假设 \(g_j\) 连续模一致，也不取 \(\tau_j\) 与原密度亏损步长相等。

## 8. 不用高阶 Alexandrov–Fenchel 的替代估计

第 5 节的自测论证已经足够。这里独立验证粗界 \(Q_A(h_B)\le C_n a\)，作为 (15) 和 (16) 量级的检查。

令 \(P(t)=|(1-t)A+tB|\)，\(R(t)=P(t)^{1/n}\)。凹性和端点切线给出

\[
 1+t(b^{1/n}-1)\le R(t)\le 1+t(m-1)\quad(0\le t\le1).
\]

两条直线相距至多 \(a\)，且 \(|m-1|+|b-1|\le C a\)。因此 \(\sup_{[0,1]}|P(t)-1|\le C'_n a\)。\(P\) 次数至多为 \(n\)，用节点 \(0,1/n,\ldots,1\) 上的 Lagrange 插值可得 \(|P''(0)|\le C''_n a\)。两次求导恒等式为

\[
 Q_A(h_B)=(m-1)^2-\frac{P''(0)}{n(n-1)}.
\]

这给出所需粗上界。半正定性仍可用 **OQ.positive**，对支撑函数差的 Cauchy–Schwarz 只需在它们的线性组合上用半正定性。此替代证明中 \(b\) 的一致正下界来自 (8) 的有限维最小化，不需要借助 (15)。
