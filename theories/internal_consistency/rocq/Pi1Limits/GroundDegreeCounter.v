(** Fully explicit separation and order counterexamples. Each law is
    compiled closed once and weakened into the final challenge binder. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs DirectRFiniteData
 DirectRFiniteSpecialization DirectRFunctionalSeparation.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationSize GroundDegreeSelector
 GroundDegreeTableSize GroundDegreeTableRank GroundDegreeShape GroundDegreeObserverRank GroundDegreeRawFamilies
 GroundDegreeMembership GroundDegreeLawArguments GroundDegreeEqualitySuffix.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FiniteTables FiniteData FiniteSpecialization FunctionalSeparation.
Unset Implicit Arguments.

Definition values q:=data_arguments q++codes q.
Definition counter q A : closed_term :=lam A(app(table_apply V0(map(@lift_closed 1)(values q)))(lift_closed top_proof)).
Theorem rejects c A B r: Typed ε A(𝓤 r)-> Typed ε(data_observation_type B)(𝓤 r)->
 A=ᵝ data_observation_type B->replace(data_substitution(S c))B=ᵝ Neg Top ->
 Typed ε(counter(S c)A)(Neg A).
Proof.
 intros ta tb obs denies;unfold counter;apply(tLam ta).
 set(G:=ε & A). pose proof(tV G fzero)as v.
 change (Typed G V0(shift A)) in v;replace (shift A) with (@lift_closed 1 A) in v by(now rewrite lift_closed_shift,lift_closed_zero).
 assert(ty:Typed G V0(lift_closed(data_observation_type B))).
 { eapply tConv;[exact v|exact(lift_closed_typed G _ _ tb)|unfold lift_closed;now apply rename_equiv]. }
 pose proof(specialize c 1 G V0 B ty) as got.
 unfold values;rewrite map_app;unfold table_apply;rewrite fold_left_app.
 eapply (arrow_application _ _ _ (lift_closed Top));[|apply(lift_closed_typed G _ _ top_inhabited)].
 change (Typed G(table_apply(table_apply V0(map(@lift_closed 1)(data_arguments(S c))))
            (map(@lift_closed 1)(codes(S c))))(Neg(lift_closed Top))).
 eapply tConv;[exact got|apply neg_formation;exact(lift_closed_typed G _ _ top_formation)|].
 pose proof(rename_equiv (@empty_renaming 1) _ _ denies)as endtype.
 unfold Neg in endtype;rewrite lift_closed_zero,rename_arrow in endtype;exact endtype.
Qed.
Definition r3 m n:=counter(2+Nat.min m n)(EqAt(numeral m)(numeral n)).
Definition back n:=counter(2+n)(LeAt(numeral(S n))(numeral n)).
Theorem equality_typed m n:m<>n ->Typed ε(r3 m n)(R3 m n).
Proof. intro neq;apply(rejects _ _ (eq_suffix(numeral m)(numeral n)) 6);
 [apply eq_at_formation|apply eq_observation_formation|apply eq_observation_beta|apply different,neq];apply Foundations.numeral_typed. Qed.
Theorem back_typed n:Typed ε(back n)(Neg(LeAt(numeral(S n))(numeral n))).
Proof. apply(rejects _ _ (order_suffix(numeral(S n))(numeral n))6);
 [apply order_at_formation|apply order_observation_formation|apply order_observation_beta|apply no_back_suffix];apply Foundations.numeral_typed. Qed.

Lemma field_member q t:In t(admissions q++map(horn_term q)laws)->In t(observation q).
Proof. intro mem;unfold observation;apply in_app_iff;now right. Qed.
Lemma value_cost q t:In t(values q)-> stamp t<=7 /\ nodes t<=budget q+law_budget q*nodes Bottom.
Proof.
 intros [data|law]%in_app_iff.
 - split;[pose proof(GroundDegreeTableRank.data q t data);lia|pose proof(data_limits q t data);lia].
 - assert(member:exists e,t=finish e /\ In e(observation q)).
   { apply in_app_iff in law as [a|h].
     - apply in_map_iff in a as [e [<- found]];exists e;split;[reflexivity|apply field_member,in_app_iff;now left].
     - apply in_map_iff in h as [H [<- found]];exists(horn_term q H);split;[reflexivity|apply field_member,in_app_iff;right;now apply in_map]. }
   destruct member as [e [-> active]];split;[eapply Nat.le_trans;[apply finished|exact(GroundDegreeObserverRank.fields q e active)]|].
   unfold finish;eapply Nat.le_trans;[apply(compile_cost _ _ _ (nodes Bottom));[apply nodes_positive|intro;lia]|];
     pose proof(observation_limit _ _ active);nia.
Qed.
Lemma rank_limit q A:stamp(counter q A)<=Nat.max(S(stamp A))7.
Proof. unfold counter;cbn [stamp];apply Nat.max_le_compat_l,Nat.max_lub.
 - apply GroundDegreeTableRank.feed;[intros t [x [<- h]]%in_map_iff;rewrite lift;exact(proj1(value_cost q x h))|cbn [stamp V0];lia].
 - rewrite lift;vm_compute;lia.
Qed.
Theorem r3_certificate m n:m<>n->certified(r3 m n)(R3 m n)31.
Proof. intro neq;apply(read _ _ 15);[|now apply equality_typed].
 unfold r3;eapply Nat.le_trans;[apply rank_limit|].
 unfold EqAt;cbn [stamp];rewrite lift;pose proof(numeral_grade m);pose proof(numeral_grade n).
 assert(stamp Equality<=14) by(vm_compute;lia);lia. Qed.
Lemma size_limit q A : nodes(counter q A)<=nodes A+2+nodes top_proof+1+
 31*S(budget q+law_budget q*nodes Bottom).
Proof.
 unfold counter;cbn [nodes];rewrite spine_cost,lift_size.
 assert(items:forall xs,(forall x,In x xs->nodes x<=budget q+law_budget q*nodes Bottom)->
 cost(map(@lift_closed 1)xs)<=length xs*S(budget q+law_budget q*nodes Bottom)).
 { induction xs;intro ok;cbn [cost map length fold_right];[lia|].
   specialize(IHxs ltac:(intros;apply ok;now right));rewrite lift_size.
   pose proof(ok a (or_introl eq_refl));unfold cost in IHxs;lia. }
 specialize(items (values q)ltac:(intros;now apply value_cost)).
 change (length(values q)) with 31 in items;cbn [nodes V0];lia.
Qed.
Theorem r3_nodes m n:let q:=2+Nat.min m n in nodes(r3 m n)<=
 nodes Equality+2+2*nodes zero+(m+n)*(1+nodes successor)+3+nodes top_proof+
 31*S(budget q+law_budget q*nodes Bottom).
Proof. intro q;unfold r3;eapply Nat.le_trans;[apply size_limit|];unfold EqAt;
 cbn [nodes];rewrite lift_size,!numeral_size;unfold q;lia. Qed.
Print Assumptions r3_certificate.
Print Assumptions r3_nodes.
Print Assumptions back_typed.
