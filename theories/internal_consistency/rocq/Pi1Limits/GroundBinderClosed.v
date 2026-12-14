(** Introduce the domain, Good witness and bounded-range assumption. The
    inputs at numerals live in the empty context, as in the matrix recursion. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Literals SortBounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFoundations
 DirectRFunctionalTranslation DirectRFunctionalBounded DirectRFunctionalCases DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundDegreeShape GroundDegreeMarks GroundDegreeCases GroundDegreeWireSize
 GroundOpenCases GroundOpenRange GroundOpenCode GroundBinderPrice GroundBinderMatrix GroundBinderShell GroundProofArguments.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes Foundations FirstOrder RankEstimate.
Unset Implicit Arguments.

Definition adm:=GoodAt(@V0 0).
Definition range_at {n} (x:Term nat n) N:=LeAt x(lift_closed(Codes.numeral N)).
Definition upper N:=range_at (shift(@V0 0)) N.
Definition frame N:=ε & Domain & adm & upper N.
Definition x:Term nat 3:=shift(shift(@V0 0)).
Definition g:Term nat 3:=shift(@V0 1).
Definition sign_at {k n} (p:formula(S k)) sign (v:Fin k->nat) (x:Term nat n):=
 translate_formula(signed sign p)(fin_match x (GroundProofArguments.digits v)).
Definition guards {n k} (v:Fin k->nat)(i:Fin k):Term nat n:=lift_closed(admitted_numeral(v i)).
Definition matrix_goal {k} (p:formula(S k)) sign v N :=
 Π Domain (Arrow (GoodAt V0) (Arrow (range_at V0 N) (Neg(sign_at p (negb sign) v V0)))).
Definition term {k} (p:formula(S k)) sign v N (row:nat->Term nat 0):=
 lam Domain(lam adm(lam(upper N)(GroundBinderShell.build p sign x g V0
   (GroundProofArguments.digits v)(guards v) N(fun i=>lift_closed(row i))))).
Lemma shift_sign {k n} p b (v:Fin k->nat) (s:Term nat n):
 shift(sign_at p b v s)=sign_at p b v(shift s).
Proof.
 unfold sign_at;rewrite shift_instance;apply FunctionalTranslation.formula_ext.
 intro i;dependent elimination i as[fzero|fsucc i];[reflexivity|].
 symmetry;apply lift_closed_shift.
Qed.
Lemma raised_type N:
 Typed(frame N)x(lift_closed Domain) /\ Typed(frame N)g(GoodAt x) /\ Typed(frame N)V0(range_at x N).
Proof.
 assert(t:Typed (ε & Domain) V0(lift_closed Domain))by exact(tV(ε & Domain)fzero).
 pose proof(weakening RankSorts _ _ adm t)as a;rewrite <-lift_closed_shift in a.
 pose proof(weakening RankSorts _ _ (upper N)a)as b;rewrite <-lift_closed_shift in b.
 split;[exact b|]. split.
 - pose proof(weakening RankSorts _ _ (upper N)(tV(ε & Domain & adm) fzero))as hg.
   change(Typed(frame N)g(shift(shift adm)))in hg;unfold adm in hg;now rewrite !FunctionalCases.shift_good in hg.
 - pose proof(tV(frame N)fzero)as hi;change(Typed(frame N)V0(shift(upper N)))in hi.
   unfold upper,range_at in hi;rewrite FunctionalBounded.shift_order,<-lift_closed_shift in hi;exact hi.
Qed.
Definition branches {k} (p:formula(S k)) sign :=
 Nat.max(fixed(retained p)(negb sign))
 (Nat.max(stamp Domain)(Nat.max(stamp Good)(Nat.max(stamp Order)
    (stamp(template(signed(negb sign)p))+constants)))).
Lemma frame_price N c : Nat.max(stamp Domain)(Nat.max(stamp Good)(Nat.max(stamp Order)constants))<=c ->
 ContextLiterals(frame N)c /\ ContextShape(frame N)c.
Proof.
 intros room;assert(good:stamp adm<=c)by(unfold adm,GoodAt,lift_closed;cbn [stamp];rewrite stamp_rename;change(Nat.max(stamp Good)0<=c);lia).
 assert(h:stamp(upper N)<=c).
 { unfold upper,range_at,LeAt,lift_closed;cbn [stamp];rewrite !stamp_rename;change(Nat.max(Nat.max(stamp Order)0)(stamp(Codes.numeral N))<=c);pose proof(numbers N);lia. }
 pose proof(bounds adm);pose proof(bounds(upper N));pose proof(bounds Domain).
 unfold frame;cbn [ContextLiterals ContextShape];repeat split;lia.
Qed.
Lemma world N : @wf nat RankSorts 3 (frame N).
Proof.
 assert(n0:@wf nat RankSorts 1 (ε & Domain))by(apply(wf_cons _ wf_empty domain_formation)).
 assert(tx:Typed (ε & Domain) V0(lift_closed Domain))by exact(tV(ε & Domain) fzero).
 assert(a:Typed(ε & Domain)adm(𝓤 12))by apply(FunctionalCases.good_at_formation _ V0 tx).
 apply(wf_cons 6 (wf_cons _ n0 a)). unfold upper,range_at;apply FunctionalBounded.order_formation;
 [rewrite lift_closed_shift;exact(weakening RankSorts _ _ adm tx)|apply lift_closed_typed,numeral_typed].
Qed.

Definition bytes_bound {k} (p:formula(S k)) sign (v:Fin k->nat) N limit :=
 let a:=sign_at p (negb sign) v x in
 let size:=GroundOpenRange.budget (GroundBinderMatrix.retained p)(negb sign)N
   (shift x)(shift g)(shift(@V0 2))
   (fun j=>shift(@GroundProofArguments.digits 3 k v j))(fun j=>shift(@guards 3 k v j))(1+limit+2) in
 S(nodes Domain+S(nodes adm+S(nodes(upper N)+S(nodes a+size)))).
Lemma annotation_stamp {k}(q:formula(S k))(v:Fin k->nat):
 stamp(sign_at q true v x)<=stamp(template q)+constants.
Proof.
 unfold sign_at;cbn [signed];rewrite <-GroundBinderPrice.instance;apply substitution. intro i;dependent elimination i as[fzero|fsucc i].
 - change(0<=constants);lia.
 - change (stamp(@lift_closed 3 (Codes.numeral(v i)))<=constants);unfold lift_closed;rewrite stamp_rename;apply numbers.
Qed.

Theorem construct {k} (p:formula(S k)) sign (v:Fin k->nat) N row c limit
 (room:branches p sign<=c)
 (rows:forall i,i<=N-> Typed ε (row i)(translate_formula(signed sign p)
  (fin_match(@lift_closed 0 (Codes.numeral i))(GroundProofArguments.digits v))) /\
  stamp(row i)<=c /\ nodes(row i)<=limit):
 let t:=term p sign v N row in
 Typed ε t(matrix_goal p sign v N) /\ nodes t<=bytes_bound p sign v N limit /\ stamp t<=S c.
Proof.
 pose proof(room)as credits;unfold branches in credits.
 assert(fee:Nat.max (stamp Domain)(Nat.max(stamp Good)(Nat.max(stamp Order)constants))<=c)by lia.
 destruct(frame_price N c fee)as[lit shape]. destruct(raised_type N)as[tx [tg th]].
 assert(small:stamp(point p sign x (GroundProofArguments.digits v))<=c).
 { pose proof(annotation_stamp (signed(negb sign)p)v)as bill. transitivity (stamp(template(signed(negb sign)p))+constants);[exact bill|lia]. }
 assert(digits':forall j, Typed(frame N)(@GroundProofArguments.digits 3 k v j)(lift_closed Domain) /\
    stamp(@GroundProofArguments.digits 3 k v j)<=c).
 { intro j;split;[apply lift_closed_typed,numeral_typed|]. unfold GroundProofArguments.digits,lift_closed.
   rewrite stamp_rename;pose proof(numbers(v j));lia. }
 assert(guards':forall j,Typed(frame N)(@guards 3 k v j)(GoodAt(GroundProofArguments.digits v j)) /\
   stamp(@guards 3 k v j)<=c).
 { intro j;split.
   - pose proof(lift_closed_typed(frame N)_ _(admitted_numeral_typed(v j)))as ty;unfold GoodAt in ty.
     rewrite lift_closed_zero in ty;exact ty.
   - unfold guards,lift_closed;rewrite stamp_rename;pose proof(numbers(v j));lia. }
 assert(row':forall i,i<=N->Typed(frame N)(lift_closed(row i))(sign_at p sign v(lift_closed(Codes.numeral i))) /\
     stamp(@lift_closed 3(row i))<=c /\ nodes(@lift_closed 3(row i))<=limit).
 { intros i sel;destruct(rows i sel)as[ty [cap size]]. split.
   - pose proof(lift_closed_typed(frame N)_ _ ty)as here;rewrite GroundDegreeDiagram.lifted_formula in here.
     unfold sign_at;erewrite FunctionalTranslation.formula_ext;[exact here|].
     intro j;dependent elimination j as[fzero|fsucc j];unfold GroundProofArguments.digits;
      cbn [fin_match];now rewrite lift_closed_zero.
   - unfold lift_closed;rewrite stamp_rename,nodes_rename;auto. }
 destruct(GroundBinderShell.typed p sign (frame N) N x g V0 _ _ (fun i=>lift_closed(row i)) c limit (world N) lit shape
   ltac:(lia) small (conj tx (Nat.le_0_l c)) (conj tg (Nat.le_0_l c)) (conj th (Nat.le_0_l c))
   digits' guards' row')as[body [size cap]].
 assert(t0:Typed(ε & Domain) V0(lift_closed Domain))by exact(tV(ε & Domain)fzero).
 assert(t1:Typed(ε & Domain)adm(𝓤 12))by apply(FunctionalCases.good_at_formation _ V0 t0).
 assert(t2:Typed(ε & Domain & adm)(upper N)(𝓤 6)).
 { apply FunctionalBounded.order_formation;
    [rewrite lift_closed_shift;exact(weakening RankSorts _ _ adm t0)|apply lift_closed_typed,numeral_typed]. }
 unfold term,matrix_goal;split.
 - apply(tLam domain_formation),(tLam t1).
   rewrite shift_arrow;unfold range_at;rewrite FunctionalBounded.shift_order,<-lift_closed_shift.
   apply(tLam t2).
   match type of body with Typed _ ?subject _ =>
     change(Typed(frame N) subject (shift(shift(Neg(sign_at p (negb sign)v V0))))) end.
   rewrite !shift_neg,!shift_sign;exact body.
 - split.
   + unfold bytes_bound;cbn [nodes];apply le_n_S,Nat.add_le_mono_l,le_n_S,Nat.add_le_mono_l,le_n_S,Nat.add_le_mono_l;exact size.
   + cbn [stamp];pose proof(bounds adm);pose proof(bounds(upper N)).
     assert(s1:stamp adm<=c)by(unfold adm,GoodAt,lift_closed;cbn [stamp];rewrite stamp_rename;change(Nat.max(stamp Good)0<=c);lia).
     assert(s2:stamp(upper N)<=c)by(unfold upper,range_at,LeAt,lift_closed;cbn [stamp];rewrite !stamp_rename;
       change(Nat.max(Nat.max(stamp Order)0)(stamp(Codes.numeral N))<=c);pose proof(numbers N);lia).
     lia.
Qed.
Print Assumptions construct.
