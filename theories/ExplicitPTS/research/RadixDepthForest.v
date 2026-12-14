From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixDepthPorts RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixAddressed RadixInternBank.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixAddressed.
Definition encoded w t:=digits(S(S w))(token_word t).
Definition encoded_list w ts:=map(encoded w)ts.
Definition state {A:Set} w ts ds acc zs(o:term label A):=run(words(encoded_list w ts))(words(map(digits(S w))ds))(words(encoded_list w acc))(flags zs)o.
Definition binary op:=match op with app_tag=>false|_=>true end.
Definition branch_word w op:2<=w->encoded w(binary_token op)=true::true::low(RadixOperandEvents.Operator op)::high(RadixOperandEvents.Operator op)::digits(w-2)0.
Proof. destruct w as[|[|w]],op;cbn;intros;try lia;now rewrite Nat.sub_0_r. Qed.
Definition scalar_token a b n:=if b:bool then index_token n else if a:bool then global_token n else rank_token n.
Lemma tagged w a b n:a&&b=false->encoded w(scalar_token a b n)=a::b::digits w n.
Proof. intro H;unfold encoded;assert(E:token_word(scalar_token a b n)=bitnum a(bitnum b n)).
 { destruct a,b;try discriminate;cbn [scalar_token token_word bitnum Nat.b2n];unfold bitnum;cbn;lia. }
 now rewrite E,!digits_bit. Qed.
Definition leaf_d a b n:=if negb a&&b then S n else 0.
Lemma scalar_step {A:Set} w a b n ts ds acc zs(o:term label A):a&&b=false->n<2^w->
 let t:=scalar_token a b n in let u:=leaf_d a b n in exists d,W.path pos table(state w(t::ts)ds acc zs o)d d
 (state w ts(u::ds)(t::acc)((u=?0)::zs)o) /\ d<=2*w+5.
Proof. intros Non Num t u;set(bs:=digits w n).
 assert(H:encoded w t=a::b::bs)by(apply tagged;exact Non).
 change(state w(t::ts)ds acc zs o)with(run(push(word(encoded w t))(words(encoded_list w ts)))(words(map(digits(S w))ds))(words(encoded_list w acc))(flags zs)o).
 change(state w ts(u::ds)(t::acc)((u=?0)::zs)o)with(run(words(encoded_list w ts))(push(word(digits(S w)u))(words(map(digits(S w))ds)))
 (push(word(encoded w t))(words(encoded_list w acc)))(c(Flag(u=?0))[flags zs])o);rewrite H.
 destruct a,b;try discriminate;unfold u,leaf_d;cbn [negb andb Nat.eqb].
 all:eexists;split;[next;next;next;eapply W.link;[apply leaf|];
 unfold bs;rewrite digits_length,digits_number by assumption;unfold leaf_value;cbn [Nat.b2n andb];rewrite ?Nat.add_1_r;fire|unfold bs;rewrite digits_length;lia].
Qed.
Lemma branch_step {A:Set} w op l r ts ds acc zs(o:term label A):2<=w->l<2^(S w)->r<2^(S w)->
 let t:=binary_token op in let u:=R.combine_depth op l r in exists d,W.path pos table(state w(t::ts)(l::r::ds)acc zs o)d d
 (state w ts(u::ds)(t::acc)((u=?0)::zs)o) /\ d<=3*w+13.
Proof. intros Two L Bound t u.
 set(blob:=word(encoded w t):term label A);set(kont:=c Branch[words(map(digits(S w))ds);blob;words(encoded_list w ts);words(encoded_list w acc);flags zs;o]).
 assert(Rule:R.combine_depth op l r=Nat.max l(r-Nat.b2n(binary op)))by(destruct op;unfold R.combine_depth,binary;cbn [Nat.b2n];rewrite ?Nat.sub_1_r,?Nat.sub_0_r;reflexivity).
 destruct(@maximum A(S w)l r(binary op)kont L Bound)as[side M];rewrite <-Rule in M.
 change(state w(t::ts)(l::r::ds)acc zs o)with(run(push blob(words(encoded_list w ts)))(push(word(digits(S w)l))(push(word(digits(S w)r))(words(map(digits(S w))ds))))(words(encoded_list w acc))(flags zs)o).
 change(state w ts(u::ds)(t::acc)((u=?0)::zs)o)with(run(words(encoded_list w ts))(push(word(digits(S w)u))(words(map(digits(S w))ds)))
 (push blob(words(encoded_list w acc)))(c(Flag(u=?0))[flags zs])o).
 unfold kont,blob,t in *;rewrite (branch_word op Two)in M|-*;destruct op. all:eexists;split;
 [next;next;next;next;next;next;next;eapply W.link;[exact M|fire]|lia].
Qed.
Fixpoint bits t:list bool:=(R.required_depth t=?0)::match t with ClosedTarget.node _ l r=>bits l++bits r|_=>[]end.
Definition fits w t:=Forall(fun z=>token_word z<2^(S(S w)))(prefix t).
Lemma req_fits w t:fits w t->R.required_depth t<2^(S w).
Proof. induction t;intro H;inversion H as[|z tail Z Rest];subst;cbn [R.required_depth];cbn [token_word Nat.pow]in Z|-*;try lia.
 apply Forall_app in Rest as[L B];specialize(IHt1 L);specialize(IHt2 B);unfold R.combine_depth;apply Nat.max_lub_lt;[exact IHt1|destruct o;first[exact IHt2|eapply Nat.le_lt_trans;[apply Nat.le_pred_l|exact IHt2]]].
Qed.
Definition atom_bound w n k:k<4->4*n+k<2^(S(S w))->n<2^w.
Proof. cbn[Nat.pow];lia. Qed.
Theorem tree {A:Set} w t:2<=w->fits w t->forall ts ds acc zs(o:term label A),
 exists d,W.path pos table(state w(rev(prefix t)++ts)ds acc zs o)d d
 (state w ts(R.required_depth t::ds)(prefix t++acc)(bits t++zs)o) /\ d<=(3*w+13)*ClosedTarget.size t.
Proof. intros Wide;induction t as[n|n|n|op l IL r IR];intros Safe ts ds acc zs o.
 - specialize(@scalar_step A w false false n ts ds acc zs o eq_refl)as P.
   assert(n<2^w)by(inversion Safe as[|? ? Z];cbn [token_word Nat.pow]in Z;lia).
   destruct(P H)as[d[Run C]];exists d;split;[exact Run|cbn [ClosedTarget.size];lia].
 - specialize(@scalar_step A w true false n ts ds acc zs o eq_refl)as P.
   assert(n<2^w)by(inversion Safe as[|? ? Z];cbn [token_word Nat.pow]in Z;lia).
   destruct(P H)as[d[Run C]];exists d;split;[exact Run|cbn [ClosedTarget.size];lia].
 - specialize(@scalar_step A w false true n ts ds acc zs o eq_refl)as P.
   assert(n<2^w)by(inversion Safe as[|? ? Z];cbn [token_word Nat.pow]in Z;lia).
   destruct(P H)as[d[Run C]];exists d;split;[exact Run|cbn [ClosedTarget.size];lia].
 - inversion Safe as[|? ? Hd F];apply Forall_app in F as[L B].
   destruct(IR B(rev(prefix l)++binary_token op::ts)ds acc zs o)as[dr[Right Cr]].
   destruct(IL L(binary_token op::ts)(R.required_depth r::ds)(prefix r++acc)(bits r++zs)o)as[dl[Left Cl]].
   destruct(@branch_step A w op(R.required_depth l)(R.required_depth r)ts ds(prefix l++prefix r++acc)(bits l++bits r++zs)o Wide(req_fits L)(req_fits B))
    as[dp[Top Cp]];exists(dr+(dl+dp));split.
   + cbn [prefix rev bits R.required_depth];rewrite rev_app_distr,<-!app_assoc;cbn [List.app];repeat rewrite <-app_assoc.
     eapply W.link;[exact Right|];eapply W.link;[exact Left|exact Top].
   + cbn [ClosedTarget.size];nia.
Qed.
Print Assumptions tree.
Definition text:=flat_map prefix.
Definition bank:=flat_map bits.
Lemma reverse_words {A:Set} w xs:forall seen(o:term label A),W.path pos table(equation(words(encoded_list w xs))(c Reverse[words(encoded_list w seen);o]))
 (S(length xs))(S(length xs))(state w(rev xs++seen)[] [] [] o).
Proof. induction xs as[|x xs IH];intros;[fire|].
 replace(S(length(x::xs)))with(1+S(length xs))by reflexivity;cbn [rev];rewrite <-app_assoc;cbn [List.app].
 eapply W.step with(v:=1);[apply W.firing;reflexivity|apply(IH(x::seen))].
Qed.
Lemma drop {A:Set} xs(stk out zs o:term label A):W.path pos table(equation(word xs)(c Drop[stk;out;zs;o]))
 (S(length xs))(S(length xs))(equation stk(c Drain[out;zs;o])).
Proof. induction xs;[fire|cbn [length];eapply W.step with(v:=1)(n:=S(length xs))(w:=S(length xs));[apply W.firing;reflexivity|apply IHxs]]. Qed.
Lemma drain {A:Set} w ds(out zs o:term label A):W.path pos table(equation(words(map(digits(S w))ds))(c Drain[out;zs;o]))
 (1+(w+3)*length ds)(1+(w+3)*length ds)(equation(c Done[out;zs])o).
Proof. induction ds;[rewrite Nat.mul_0_r;fire|].
 replace(1+(w+3)*length(a::ds))with(1+(S(length(digits(S w)a))+(1+(w+3)*length ds)))by(rewrite digits_length;cbn [length];lia).
 next;eapply W.link;[apply drop|exact IHds]. Qed.
Lemma forest {A:Set} w ts:2<=w->Forall(fits w)ts->forall tail ds acc zs(o:term label A),
 exists d,W.path pos table(state w(rev(text ts)++tail)ds acc zs o)d d
 (state w tail(map R.required_depth ts++ds)(text ts++acc)(bank ts++zs)o) /\ d<=(3*w+13)*length(text ts).
Proof. intros Wide Good;induction Good as[|t ts Rt All IH];intros tail ds acc zs o;[exists 0;split;[constructor|lia]|].
 destruct(IH(rev(prefix t)++tail)ds acc zs o)as[d0[Tail C0]].
 destruct(@tree A w t Wide Rt tail (map R.required_depth ts++ds)(text ts++acc)(bank ts++zs)o)as[d1[Head C1]].
 exists(d0+d1);split.
 - unfold text,bank in *;cbn [map flat_map List.app];rewrite rev_app_distr,<-!app_assoc;cbn [List.app];repeat rewrite <-app_assoc.
   eapply W.link;[exact Tail|exact Head].
 - change(length(text(t::ts)))with(length(prefix t++text ts));rewrite length_app,prefix_length;nia.
Qed.
Lemma enough_roots ts:length ts<=length(text ts).
Proof. induction ts;[reflexivity|change(S(length ts)<=length(prefix a++text ts));rewrite length_app,prefix_length;
 destruct a;cbn [ClosedTarget.size];lia]. Qed.
Lemma fits_forest w ts:Forall(fun z=>token_word z<2^(S(S w)))(text ts)->Forall(fits w)ts.
Proof. induction ts;intro H;[constructor|]. change(Forall (fun z=>token_word z<2^(S(S w)))(prefix a++text ts))in H;apply Forall_app in H as[L R];constructor;auto. Qed.
Theorem source {A:Set} w ts:2<=w->Forall(fun z=>token_word z<2^(S(S w)))(text ts)->forall(o:term label A),
 exists d,W.path pos table(equation(words(encoded_list w(text ts)))(c Reverse[nil;o]))d d
 (equation(c Done[words(encoded_list w(text ts));flags(bank ts)])o) /\d<=(4*w+17)*length(text ts)+3.
Proof. intros Wide Good o;pose proof(@reverse_words A w(text ts)[]o)as Rev;rewrite app_nil_r in Rev.
 destruct(@forest A w ts Wide(@fits_forest w ts Good)[] [] [] [] o)as[d[Run C]];rewrite !app_nil_r in Run.
 eexists;split.
 - eapply W.link;[exact Rev|];eapply W.link;[exact Run|];next;apply drain.
 - rewrite length_map;pose proof(enough_roots ts);nia. Qed.
Print Assumptions source.
