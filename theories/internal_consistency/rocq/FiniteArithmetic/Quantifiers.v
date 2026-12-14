(** In an order-bounded quantifier the upper endpoint is an older variable.
    Every smaller ordinal has the same margin. Conversely the actual finite
    order forces any eligible H element to name one such ordinal. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HSetoidSemantics
 HInterpretation FullNATInterpretation HFiniteMarginSemantics EAInterpretation ArithmeticSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From EqualityPatterns Require Ordinals Countertuple FiniteTruth.
From FiniteReflection Require Diagram.
From CutTransfer Require Ground Transfer.
From FiniteArithmetic Require Atoms.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Module F := FiniteModel.
Inductive fragment (ext:formula->Prop) : formula -> Prop :=
| equal i j : fragment ext(Eq(Var i)(Var j))
| zero i : fragment ext(Rel1 0(Var i))
| order i j : fragment ext(le(Var i)(Var j))
| successor i j : fragment ext(Rel2 1(Var i)(Var j))
| negative p : fragment ext p -> fragment ext(Not p)
| implication p q : fragment ext p -> fragment ext q -> fragment ext(Imp p q)
| universal j p : fragment ext p -> fragment ext(All(Imp(le(Var 0)(Var(S j)))p))
| graph p : ext p -> fragment ext p.
Definition core:=fragment(fun _=>False).
Lemma bounded_core p (h:core p):bounded p.
Proof. induction h;try contradiction;constructor;auto. Qed.

Definition accurate k m p := forall v (rho:hs_valuation(F.model k)),
 (forall i,v i + m <= k) -> (forall i,Atoms.names k(rho i)(v i)) ->
 (hs_formula_denote(F.model k)rho(full_nat_translation m p) <->
 predicate_arithmetic_denote(fun i=>N.of_nat(v i))p).
Theorem extend k m ext (laws:forall p,ext p->accurate k m p) p (h:fragment ext p) : accurate k m p.
Proof.
 induction h;intros v rho fit named.
 - change(rho i=rho j <-> N.of_nat(v i)=N.of_nat(v j)).
   rewrite(Atoms.eq_names _ _ _ _ _ (named i)(named j));lia.
 - rewrite(Atoms.zero_at _ _ _ _ _ (named i));cbn [predicate_arithmetic_denote term_denote];lia.
 - rewrite(Atoms.order _ _ _ _ _ _ _ (named i)(named j));cbn [le predicate_arithmetic_denote term_denote];lia.
 - rewrite(Atoms.succ_at _ _ _ _ _ _ _ (named i)(named j) ltac:(specialize(fit j);lia)).
   cbn [predicate_arithmetic_denote term_denote];lia.
 - change((~ hs_formula_denote (F.model k) rho(full_nat_translation m p)) <-> ~predicate_arithmetic_denote (fun i=>N.of_nat(v i)) p).
   rewrite (IHh v rho fit named);reflexivity.
 - change((hs_formula_denote (F.model k) rho(full_nat_translation m p) -> hs_formula_denote (F.model k) rho(full_nat_translation m q)) <-> (predicate_arithmetic_denote (fun i=>N.of_nat(v i))p -> predicate_arithmetic_denote (fun i=>N.of_nat(v i))q)).
   rewrite(IHh1 v rho fit named),(IHh2 v rho fit named);reflexivity.
 - set(ar:=fun i=>N.of_nat(v i)).
   change ((forall a, hs_formula_denote (F.model k)(hs_extend (F.model k) a rho)(h_nat_minus_template m) ->
     hs_formula_denote (F.model k) (hs_extend (F.model k) a rho)(full_nat_translation m(le(Var 0)(Var(S j)))) ->
     hs_formula_denote (F.model k) (hs_extend (F.model k) a rho)(full_nat_translation m p)) <->
     forall t,(t<=ar j)%N -> predicate_arithmetic_denote(extend_valuation t ar)p).
   assert (body:forall l a, l<=v j -> Atoms.names k a l ->
     (hs_formula_denote (F.model k) (hs_extend (F.model k) a rho)(full_nat_translation m p) <->
      predicate_arithmetic_denote(extend_valuation(N.of_nat l)ar)p)).
   { intros l a sm name.
     pose(vv:=fun i=>match i with 0=>l|S i=>v i end).
     apply (iff_trans (IHh vv (hs_extend (F.model k) a rho) ltac:(intros [|i];unfold vv;[specialize(fit j);lia|apply fit])
       ltac:(intros [|i];[exact name|apply named]))).
     rewrite <-!ea_superexp_translation_standard;apply formula_denote_ext;intros [|i];reflexivity. }
   split.
   + intros all t sm;set(l:=N.to_nat t);assert(small:l<=v j) by (unfold ar in sm;unfold l;lia).
     assert(room:l+m<=k) by (specialize(fit j);lia).
     pose(a:=F.ordinal_element k l ltac:(lia));assert(name:Atoms.names k a l)by reflexivity.
     rewrite <-(N2Nat.id t);apply(body l a small name),all.
     * exact(Ordinals.ordinal_in_domain k m _ l _ room eq_refl).
     * apply(Atoms.order k (hs_extend (F.model k) a rho)m 0 (S j) l (v j) name (named j)),small.
   + intros all a dom below;destruct(Atoms.bounded_element k _ m 0 (S j)(v j)(named j)below)as [l [small name]].
     apply(body l a small name),all;unfold ar;lia.
 - eapply laws;eassumption.
Qed.
Theorem correspondence k m p (h:core p) : accurate k m p.
Proof. exact(extend k m _ (fun _ no=>False_rect _ no) p h). Qed.
Theorem from_row m xs p (proof:accurate (Ground.largest xs+m) m p)(sc:scoped(length xs)p=true)
 (counter:~predicate_arithmetic_denote(Ground.assignment xs)p) :
 ~Diagram.T.den (Ground.largest xs+m) 0(full_nat_translation m(Ground.sentence xs p)).
Proof.
 set(k:=Ground.largest xs+m).
 assert(fit:forall i,nth i xs 0+m<=k)by(intro i;unfold k;pose proof(Ground.fits xs i);lia).
 pose(v:=fun i=>nth i xs 0);pose(rho:=fun i=>F.ordinal_element k (v i) ltac:(unfold v;specialize(fit i);lia)).
 intro den;apply counter. apply(proj1(proof v rho fit ltac:(intro;reflexivity))).
 apply(Countertuple.open_prefix k m p(length xs)(fun _=>F.base k)rho).
 - intro i;apply F.ext;change(FiniteCodes.ordinal(nth(length xs+i)xs 0)=0);now rewrite nth_overflow by lia.
 - intros i _ env same;apply(Ordinals.ordinal_in_domain k m env (v i) _ (fit i) same).
 - assert(closed:scoped 0(full_nat_translation m(Ground.sentence xs p))=true)
   by (apply full_nat_translation_scoped;unfold Ground.sentence;rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r;exact sc).
   exact(proj1(hfm_h_ext_scoped _ _ 0 _ _ closed ltac:(intros;lia))den).
Qed.
Theorem countertuple m xs p (proof:core p)(sc:scoped(length xs)p=true)
 (counter:~predicate_arithmetic_denote(Ground.assignment xs)p) :
 ~Diagram.T.den (Ground.largest xs+m) 0(full_nat_translation m(Ground.sentence xs p)).
Proof. apply from_row;auto;apply correspondence,proof. Qed.
Definition refuter m b xs p proof sc counter :=
 @Transfer.refute b _ _ (countertuple m xs p proof sc counter).
Print Assumptions correspondence.
Print Assumptions refuter.
