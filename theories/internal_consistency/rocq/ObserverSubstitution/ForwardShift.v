(** Uniform EA weakening of an arbitrary finite observation or argument bank.
    The new observer checks the original proof code verbatim. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticDomainDeductions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHornProofs ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftBranches ForwardLookup ForwardBudget ForwardInduction ForwardFrames ForwardShiftBranches.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.

Definition canonical G P tag d j k a E F t y q a' E' t' q' d'
 (fields:ArithmeticFactTransport.fields G [a';E';t';q';d'] [a;E;t;q;d])
 (I:derives G (prior P d)) (O:derives G (old P (op tag) [a;E;t;q;d]))
 (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P j k a E F q d))
 (go:derives G (prior P d')->derives G (old P (op tag) [a';E';t';q';d'])->
 derives G (rawf P Shift [k;t';y])->derives G (aligned P j k a' E' F q' d')->derives G (new P (op tag) [a';F;y;q';d'])):
 derives G (new P (op tag) [a;F;y;q;d]).
Proof.
 destruct fields as [Ha [He [Ht [Hq [Hd _]]]]].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [a';F;y;q';d']);[repeat split;first [assumption|apply eq_reflexivity|exact tt]|].
 apply go.
 - eapply ArithmeticPrefixRules.restrict;[exact I|eapply right_equality;[exact Hd|apply reflexive]].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [a;E;t;q;d]);[|exact O];repeat split;first [apply symmetry;assumption|exact tt].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [k;t;y]);[|exact S0];repeat split;first [apply eq_reflexivity|apply symmetry;exact Ht|exact tt].
 - apply and_intro.
   + pose proof (eq_subst G E E' (policy (map_terms sh P) (sh k) (Var 0) (sh F))) as h.
     unfold inst in h;rewrite !policy_sub,!map_sh,!instantiate_shift_term in h;exact (h (symmetry _ _ _ He) (and_left _ _ _ A)).
   + unpack A;unfold reserve;apply and_intro.
     * eapply left_equality;[apply ArithmeticEquality.addition_right,symmetry;exact Hd|exact fuel].
     * apply and_intro;[eapply left_equality;[apply symmetry;exact Ha|exact label]|apply and_intro;[exact envfit|]].
       eapply down;[exact tokfit|eapply right_equality;[exact Hq|apply reflexive]].
Defined.

Local Ltac normalized P tag M I O S0 A:=
 lazymatch goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?G) _ =>
  let lift:=fresh "lift" in pose (lift:=enter G n v mat);
  let z:=fresh "ready" in pose proof (lift _ M) as z;rewrite funded_ren in z;
  unfold ArithmeticQuantifierBlocks.raise,new;rewrite fact_rename;cbn [map rename_term];
  lazymatch mat with matrix ?r ?R ?m ?H ?j ?call =>
   let fs:=head_fields r in
   lazymatch fs with [?a;?e;?t;?q;?d] =>
    eapply (canonical _ (map_terms (ArithmeticClauseFormula.up n) P) tag _ _ _ _ _ _ _ _ _ a e t q d);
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
Definition tree_step G P d j k a E F t y q (M:derives G (funded P)) (I:derives G (prior P d))
 (O:derives G (old P Tree [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P j k a E F q d)):
 derives G (new P Tree [a;F;y;q;d]).
Proof.
 eapply ObservationProgram.inversion;[fund_part M|exact O|];cbn [heads branches];repeat split;unfold branch.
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
Definition children_step G P d j k a E F t y q (M:derives G (funded P)) (I:derives G (prior P d))
 (O:derives G (old P Children [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P j k a E F q d)):
 derives G (new P Children [a;F;y;q;d]).
Proof.
 eapply (cases_for _ _ args_group);[fund_part M|exact O|];cbn [args branches];repeat split;unfold branch.
 all:normalized P false M I O S0 A;intros ih o s aligned0.
 - eapply nil_case;eassumption.
 - eapply cons_case;[eassumption|exact ih|exact o|exact s|exact aligned0|
   premise 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]|premise 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]].
Qed.

Definition layers G P tag d (M:derives G (funded P)) (I:derives G (prior P d)):derives G (layer P tag d).
Proof.
 unfold layer;apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 (new_bound P) _ _ M) as m;
   unfold ArithmeticQuantifierBlocks.raise in m;rewrite funded_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 (new_bound P) _ _ I) as ih;
   unfold ArithmeticQuantifierBlocks.raise in ih;rewrite prior_ren in ih.
 unfold task;do 3 apply imp_intro;destruct tag;[eapply tree_step|eapply children_step];
  [do 3 apply under;exact m|do 3 apply under;exact ih|do 2 apply under;apply here|apply under,here|apply here|
   do 3 apply under;exact m|do 3 apply under;exact ih|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Theorem all_witnesses G P (M:derives G (funded P)):derives G (All (property P)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply property_bounded|].
 pose proof (renaming _ _ S M) as m;rewrite funded_ren in m.
 apply all_intro,imp_intro,and_intro;apply layers;[apply under;exact m| |apply under;exact m|].
 all:match goal with |-derives ?J _=>change (derives J (ArithmeticInductionSyntax.before (property (map_terms (rn S) P)) (Var 0))) end;rewrite <-(property_ren P S);apply here.
Qed.

Theorem transport G P tag a E F t y q d j k (M:derives G (funded P))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P j k a E F q d)):
 derives G (new P (op tag) [a;F;y;q;d]).
Proof. pose proof (all_elim _ _ d (all_witnesses G P M)) as B;rewrite instance in B;destruct tag;
 eapply run_layer;[exact M|exact (and_left _ _ _ B)|exact O|exact S0|exact A|
 exact M|exact (and_right _ _ _ B)|exact O|exact S0|exact A]. Qed.

(** Reusable in-place weakening. In applications B bounds the original body
    observer and the raw checker. The receiving width is fixed once for all
    subsequent lifts, regardless of binder depth. *)
Definition local W R V H B:=Tables W R V H V H B.
Theorem insert_head G tag W R V H B a E xs t y q d
 (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (rawfit:derives G (Le W B)) (room:derives G (Le (ceiling (scale (local W R V H B))) V))
 (label:derives G (Le a B)) (envfit:derives G (Le (binary GExtend E xs) B))
 (token:derives G (Le q B)) (witness:derives G (Le d B))
 (O:derives G (fact H (Succ V) (op tag) [a;E;t;q;d])) (S0:derives G (fact R (Succ W) Shift [Zero;t;y])):
 derives G (fact H (Succ V) (op tag) [a;binary GExtend E xs;y;q;d]).
Proof.
 pose (P:=local W R V H B).
 assert (rd:derives G (PullResources.ready P)) by (apply and_intro;[exact raw|apply and_intro;[exact obs|apply and_intro;[exact obs|apply reflexive]]]).
 assert (M:derives G (funded P)) by (apply and_intro;[exact rd|apply and_intro;assumption]).
 eapply (transport _ P tag _ _ _ _ _ _ _ Zero Zero);[exact M|exact O|exact S0|].
 apply and_intro;[apply ForwardLookup.base,rd|apply ForwardBudget.begin;assumption].
Qed.
Print Assumptions transport.
Print Assumptions insert_head.
