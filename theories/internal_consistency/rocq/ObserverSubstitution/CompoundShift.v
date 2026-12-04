(** Uniform EA weakening of an arbitrary finite observation or argument bank.
    The new observer checks the original proof code verbatim. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticDomainDeductions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHornProofs ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftInduction ShiftBranches.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.

Definition canonical G P tag d k a E F t y q a' E' t' q' d'
 (fields:ArithmeticFactTransport.fields G [a';E';t';q';d'] [a;E;t;q;d])
 (I:derives G (prior P d)) (O:derives G (old P (op tag) [a;E;t;q;d]))
 (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P k E F))
 (go:derives G (prior P d')->derives G (old P (op tag) [a';E';t';q';d'])->
 derives G (rawf P Shift [k;t';y])->derives G (aligned P k E' F)->derives G (new P (op tag) [a';F;y;q';d'])):
 derives G (new P (op tag) [a;F;y;q;d]).
Proof.
 destruct fields as [Ha [He [Ht [Hq [Hd _]]]]].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [a';F;y;q';d']);[repeat split;first [assumption|apply eq_reflexivity|exact tt]|].
 apply go.
 - eapply ArithmeticPrefixRules.restrict;[exact I|eapply right_equality;[exact Hd|apply reflexive]].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [a;E;t;q;d]);[|exact O];repeat split;first [apply symmetry;assumption|exact tt].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [k;t;y]);[|exact S0];repeat split;first [apply eq_reflexivity|apply symmetry;exact Ht|exact tt].
 - exact (align_equal _ _ _ _ _ _ (symmetry _ _ _ He) A).
Defined.

Local Ltac normalized P tag M I O S0 A:=
 lazymatch goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?G) _ =>
  let lift:=fresh "lift" in pose (lift:=enter G n v mat);
  let z:=fresh "ready" in pose proof (lift _ M) as z;rewrite models_ren in z;
  unfold ArithmeticQuantifierBlocks.raise,new;rewrite fact_rename;cbn [map rename_term];
  lazymatch mat with matrix ?r ?R ?m ?H ?j ?call =>
   let fs:=head_fields r in
   lazymatch fs with [?a;?e;?t;?q;?d] =>
    eapply (canonical _ (map_terms (ArithmeticClauseFormula.up n) P) tag _ _ _ _ _ _ _ _ a e t q d);
     [repeat split;first [read_field 0|read_field 1|read_field 2|read_field 3|read_field 4|exact tt]|
      shifted lift I|shifted lift O|shifted lift S0|shifted lift A|]
   end
  end
 end.
Local Ltac premise at_index op ts:=
 lazymatch goal with |- derives (?mat::_) _ =>
   lazymatch mat with matrix ?r ?R ?m ?H ?n ?call =>
    exact (recursive_premise _ r R m H n call at_index op ts ltac:(cbn;lia) eq_refl (here _ _))
   end end.
Definition tree_step G P d k a E F t y q (M:derives G (models P)) (I:derives G (prior P d))
 (O:derives G (old P Tree [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P k E F)):
 derives G (new P Tree [a;F;y;q;d]).
Proof.
 eapply ObservationProgram.inversion;[component M|exact O|];cbn [heads branches];repeat split;unfold branch.
 all:normalized P true M I O S0 A;intros ih o s aligned0.
 - eapply sort_case; eassumption.
 - eapply variable_case with (i:=Var 4);[eassumption|exact o|exact s|exact aligned0| |premise 0 Lookup [Var 1;Var 4;Var 3]].
   match goal with |- derives (?mat::_) _=>lazymatch mat with matrix ?r ?R ?m ?H ?n ?call=>
      exact (external_premise _ r R m H n call 0 Natural [Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end end.
 - eapply lambda_case;[eassumption|exact ih|exact o|exact s|exact aligned0|
   premise 0 Tree [Var 0;binary GExtend (Var 1) (Var 4);Var 3;Var 5;Var 6]].
 - eapply app_case;[eassumption|exact ih|exact o|exact s|exact aligned0|premise 0 Context [Var 5]|
   premise 1 Tree [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]|
   premise 2 Children [Var 0;Var 1;Var 3;Var 5;Var 7]].
Qed.
Definition children_step G P d k a E F t y q (M:derives G (models P)) (I:derives G (prior P d))
 (O:derives G (old P Children [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P k E F)):
 derives G (new P Children [a;F;y;q;d]).
Proof.
 eapply (cases_for _ _ args_group);[component M|exact O|];cbn [args branches];repeat split;unfold branch.
 all:normalized P false M I O S0 A;intros ih o s aligned0.
 - eapply nil_case;eassumption.
 - eapply cons_case;[eassumption|exact ih|exact o|exact s|exact aligned0|
   premise 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]|premise 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]].
Qed.

Definition layers G P tag d (M:derives G (models P)) (I:derives G (prior P d)):derives G (layer P tag d).
Proof.
 unfold layer;apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (new_bound P) _ _ M) as m;
   unfold ArithmeticQuantifierBlocks.raise in m;rewrite models_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (new_bound P) _ _ I) as ih;
   unfold ArithmeticQuantifierBlocks.raise in ih;rewrite prior_ren in ih.
 unfold task;do 3 apply imp_intro;destruct tag;[eapply tree_step|eapply children_step];
  [do 3 apply under;exact m|do 3 apply under;exact ih|do 2 apply under;apply here|apply under,here|apply here|
   do 3 apply under;exact m|do 3 apply under;exact ih|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Theorem all_witnesses G P (M:derives G (models P)):derives G (All (property P)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply property_bounded|].
 pose proof (renaming _ _ S M) as m;rewrite models_ren in m.
 apply all_intro,imp_intro,and_intro;apply layers;[apply under;exact m| |apply under;exact m|].
 all:match goal with |-derives ?J _=>change (derives J (ArithmeticInductionSyntax.before (property (map_terms (rn S) P)) (Var 0))) end;rewrite <-(property_ren P S);apply here.
Qed.

Theorem transport G P tag a E F t y q d k (M:derives G (models P))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P k E F)):
 derives G (new P (op tag) [a;F;y;q;d]).
Proof. pose proof (all_elim _ _ d (all_witnesses G P M)) as B;rewrite instance in B;destruct tag;
 eapply run_layer;[exact M|exact (and_left _ _ _ B)|exact O|exact S0|exact A|
 exact M|exact (and_right _ _ _ B)|exact O|exact S0|exact A]. Qed.

Theorem insert_head G P tag a E xs t y q d (M:derives G (models P)) (F:derives G (Le (binary GExtend E xs) (pool P)))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [Zero;t;y])):
 derives G (new P (op tag) [a;binary GExtend E xs;y;q;d]).
Proof. eapply transport;[exact M|exact O|exact S0|apply and_intro;[apply seed,F|apply base,M]]. Qed.
Definition parameters:=Tables (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7).
Definition sentence tag:=Nat.iter 14 All
 (Imp (models parameters) (Imp (Le (binary GExtend (Var 5) (Var 4)) (pool parameters))
 (Imp (old parameters (op tag) [Var 6;Var 5;Var 3;Var 1;Var 0])
 (Imp (rawf parameters Shift [Zero;Var 3;Var 2])
 (new parameters (op tag) [Var 6;binary GExtend (Var 5) (Var 4);Var 2;Var 1;Var 0]))))).
Theorem universal tag:derives [] (sentence tag).
Proof. do 14 apply all_intro;do 4 apply imp_intro;eapply insert_head;
 [do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions all_witnesses.
Print Assumptions transport.
Print Assumptions universal.
