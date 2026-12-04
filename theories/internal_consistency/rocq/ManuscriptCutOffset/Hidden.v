(** Open a hidden term image on the physical tape and retain the compact
    bank after opening the existential. The witness price uses only W. *)
From Stdlib Require Import Lists.List.
From ManuscriptCutOffset Require Bank Allocate Actions.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ready:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sc B R n t:=(fact R(Succ B)Scope[n;t]).
Lemma bank_ren e v f:ArithmeticOffsetSubstitutionSetup.rename_parameters f(Actions.small e v)=Actions.small(act f e)(act f v).
Proof.
 unfold Actions.small,Bank.instance,ArithmeticOffsetSubstitutionSetup.rename_parameters,ArithmeticOffsetSubstitutionSetup.map_parameters,
  ArithmeticOffsetShiftCoherenceSetup.map_parameters.
 cbn [ArithmeticOffsetSubstitutionSetup.coherence ArithmeticOffsetShiftCoherenceSetup.offset_bound
  ArithmeticOffsetShiftCoherenceSetup.completion_bound ArithmeticOffsetShiftCoherenceSetup.syntax_table
  ArithmeticOffsetShiftCoherenceSetup.offset_table ArithmeticOffsetShiftCoherenceSetup.completion_table
  ArithmeticOffsetSubstitutionSetup.source_bound ArithmeticOffsetSubstitutionSetup.source_table
  ArithmeticOffsetSubstitutionSetup.compact_offset_bound ArithmeticOffsetSubstitutionSetup.compact_offset_syntax
  ArithmeticOffsetSubstitutionSetup.compact_offset_table ArithmeticOffsetSubstitutionSetup.compact_shift_bound
  ArithmeticOffsetSubstitutionSetup.compact_shift_table ArithmeticOffsetSubstitutionSetup.compact_scope_bound
  ArithmeticOffsetSubstitutionSetup.compact_scope_table ArithmeticOffsetSubstitutionSetup.compact_bound
  ArithmeticOffsetSubstitutionSetup.compact_table ArithmeticOffsetSubstitutionSetup.scope_bound
  ArithmeticOffsetSubstitutionSetup.scope_table ArithmeticOffsetSubstitutionSetup.shift_bound
  ArithmeticOffsetSubstitutionSetup.shift_table ArithmeticOffsetSubstitutionSetup.target_bound ArithmeticOffsetSubstitutionSetup.target_table].
 rewrite Allocate.images_ren,Allocate.source_ren,Allocate.scopes_ren,Allocate.shifts_ren,
   ArithmeticRawSubstitutionModelSyntax.offsets_rename,ArithmeticRawSubstitutionModelSyntax.shifts_rename,
   ArithmeticRawSubstitutionModelSyntax.scopes_rename,ArithmeticRawSubstitutionModelSyntax.target_rename,!Allocate.completion_ren.
 reflexivity.
Qed.
Lemma physical_ren e f:rename_formula f(Actions.physical e)=Actions.physical(act f e).
Proof. unfold Actions.physical;rewrite ArithmeticOffsetShiftProgram.model_rename;reflexivity. Qed.
Definition consumer G e v k d t Z:=forall J f,(forall F,derives G F->derives J(rename_formula f F))->forall y,
 derives J(ready(Actions.small(act f e)(act f v)))->
 derives J(Le y(Bank.images(rn f(e 1))))->
 derives J(CutSpine.act_term false(act f e)(rn f k)(rn f d)(rn f t)y)->derives J(rename_formula f Z).
Theorem choose G e v n k d t Z (bank:derives G(ready(Actions.small e v)))(table:derives G(Actions.physical e))
 (image_room:derives G(Le(Bank.images(e 1))(e 19)))(cap:derives G(Le d(e 1)))(depth:derives G(Le k n))
 (scope:derives G(sc(Bank.source(e 1))(v 0)n t))(use:consumer G e v k d t Z):derives G Z.
Proof.
 pose(space:=ArithmeticScopeCarrier.carrier_bound G(e 1)(Bank.source(e 1))(reflexive _ _)).
 eapply(Actions.choose G (Actions.small e v)n k d t Z bank(transitive _ _ _ _ cap space)depth scope).
 intros J f mv y paid edge.
 pose proof(mv _ bank)as b;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,bank_ren in b.
 pose proof(mv _ table)as o;rewrite physical_ren in o.
 pose proof(mv _ image_room)as room;cbn [rename_formula] in room;rewrite Allocate.images_ren in room.
 change (derives J(Le y(rn f(Bank.images(e 1))))) in paid;rewrite Allocate.images_ren in paid.
 rewrite bank_ren in edge.
 exact(use J f mv y b paid (Actions.write _ _ _ _ _ _ _ b o room edge)).
Qed.
Theorem old G e v n k d t Z (raw:derives G(model(e 1)(e 2)(Succ(e 1))))(bank:derives G(ready(Actions.small e v)))
 (table:derives G(Actions.physical e))(room:derives G(Le(Bank.images(e 1))(e 19)))
 (cap:derives G(Le d(e 1)))(depth:derives G(Le k n))(scope:derives G(sc(e 1)(e 2)n t))
 (use:consumer G e v k d t Z):derives G Z.
Proof.
 eapply choose;[exact bank|exact table|exact room|exact cap|exact depth| |exact use].
 eapply ArithmeticScopeCarrier.lift_fact;[apply reflexive|exact raw|exact(ArithmeticOffsetSubstitutionSetup.source_model _ _ bank)|exact scope].
Qed.
Print Assumptions choose.
Print Assumptions old.
