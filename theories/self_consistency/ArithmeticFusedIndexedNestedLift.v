(** Every accepted paired environment advances through two compact maps
    and the actual shift of its substituted argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDiscreteOrder
 ArithmeticDigitBounds ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentShiftValues
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedNestedLiftSyntax ArithmeticFusedIndexedNestedSetup ArithmeticFusedIndexedNestedView
 ArithmeticFusedIndexedNestedRelation ArithmeticFusedIndexedNestedLifts ArithmeticFusedIndexedNestedPairs.
Module ArithmeticFusedIndexedNestedLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module P:=ArithmeticFusedIndexedNestedPairs.ArithmeticFusedIndexedNestedPairs.
Module S:=ArithmeticFusedIndexedNestedLiftSyntax.ArithmeticFusedIndexedNestedLiftSyntax.
Module V:=ArithmeticFusedIndexedNestedView.ArithmeticFusedIndexedNestedView.
Module L:=ArithmeticFusedIndexedNestedLifts.ArithmeticFusedIndexedNestedLifts.
Local Abbreviation rel:=A.related.
Local Abbreviation sh Q k a b:=(M.shifted (A.core Q) k a b).
Local Abbreviation map Q E F:=(M.envshift (A.core Q) E F).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition arg_bound G Q w v (s:derives G (sh Q Zero w v)):derives G (Le v (A.box Q)).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Shift [Zero;w;v] 2 s)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition regular G Q k w v E a F b X Z (m:derives G (A.conditions Q)) (cut:derives G (Le (Succ k) (A.width Q)))
 (arg:derives G (sh Q Zero w v)) (prior:derives G (S.at_code Q E)) (old:derives G (rel Q k w E F))
 (pair0:derives G (sh Q k a b)) (mx:derives G (map Q (ext E a) X)) (mz:derives G (map Q (ext F b) Z)):
 derives G (rel Q (Succ k) v X Z).
Proof.
 eapply P.node;[exact m|exact cut|exact arg|exact prior|exact old|exact mx|exact mz|].
 intros H f mv D x C y lx ly tail sx sy.
 pose proof (mv _ m) as mm;rewrite A.cond_ren in mm. pose proof (mv _ pair0) as ss;rewrite M.shifted_rename in ss.
 eapply L.regular;[exact mm|exact (mv _ cut)|exact (mv _ (arg_bound _ Q w v arg))|exact lx|exact ly|exact tail|exact ss|exact sx|exact sy].
Defined.
Definition selected G Q k w v E F a X Z (m:derives G (A.conditions Q)) (cut:derives G (Le (Succ k) (A.width Q)))
 (arg:derives G (sh Q Zero w v)) (prior:derives G (S.at_code Q E)) (old:derives G (rel Q k w E F))
 (num:derives G (V.number Q a k)) (mx:derives G (map Q (ext E w) X)) (mz:derives G (map Q (ext F (var a)) Z)):
 derives G (rel Q (Succ k) v X Z).
Proof.
 eapply P.node;[exact m|exact cut|exact arg|exact prior|exact old|exact mx|exact mz|].
 intros H f mv D x C y lx ly tail sx sy.
 pose proof (mv _ m) as mm;rewrite A.cond_ren in mm. pose proof (mv _ arg) as aa;rewrite M.shifted_rename in aa.
 pose proof (mv _ num) as nn;unfold V.number in nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 rewrite ArithmeticArgumentPruning.unary_rename in sy.
 eapply L.selected;[exact mm|exact (mv _ cut)|exact (mv _ (arg_bound _ Q w v arg))|exact lx|exact ly|exact tail|exact nn|exact aa|exact sx|exact sy].
Defined.
Definition change_source G Q E E' X (eq:derives G (Eq E' E)) (s:derives G (map Q E X)):derives G (map Q E' X).
Proof. eapply ArithmeticFactTransport.transport;[|exact s];split;[apply symmetry;exact eq|split;[apply eq_reflexivity|exact tt]]. Defined.
Definition empty G Q k w v X Z (m:derives G (A.conditions Q)) (cut:derives G (Le (Succ k) (A.width Q)))
 (arg:derives G (sh Q Zero w v)) (mx:derives G (map Q (atom GEmpty) X)) (mz:derives G (map Q (atom GEmpty) Z)):
 derives G (rel Q (Succ k) v X Z).
Proof.
 pose (md:=M.worker_model G _ (and_left _ _ _ m)).
 pose (ex:=ArithmeticEnvironmentShiftValues.empty_value G _ _ _ _ X md mx).
 pose (ez:=ArithmeticEnvironmentShiftValues.empty_value G _ _ _ _ Z md mz).
 eapply ArithmeticFactTransport.transport;[|eapply ArithmeticFusedIndexedNestedRelation.empty;[field m|eapply (A.head_bound _ Q);[exact cut|
 exact (arg_bound _ Q w v arg)|exact (ArithmeticEnvironmentMapOperations.env_field _ _ _ _ 0 mx)|exact (ArithmeticEnvironmentMapOperations.env_field _ _ _ _ 0 mz)]]].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ex|split;[apply symmetry;exact ez|exact tt]]]].
Defined.
Definition step G Q E k w F X Z v (m:derives G (A.conditions Q))
 (ih:derives G (ArithmeticInductionSyntax.before (S.property Q) E)) (data:derives G (S.fields Q E k w F X Z v)):
 derives G (rel Q (Succ k) v X Z).
Proof.
 eapply (V.view G Q k w E F _ (and_left _ _ _ (and_right _ _ _ m)) (and_left _ _ _ (and_right _ _ _ data))).
 - intros H f mv le ri;pose proof (mv _ data) as ff;rewrite S.fields_ren in ff.
   pose proof (mv _ m) as mm;rewrite A.cond_ren in mm;rewrite A.rel_ren.
   eapply empty;[exact mm|field ff|field ff|eapply change_source;[exact le|field ff]|eapply change_source;[exact ri|field ff]].
 - intros H f mv E0 F0 x h le ri old0 reg.
   pose proof (mv _ data) as ff;rewrite S.fields_ren in ff. pose proof (mv _ m) as mm;rewrite A.cond_ren in mm.
   pose proof (mv _ ih) as smaller;rewrite ArithmeticInductionSyntax.before_rename,S.property_rename in smaller.
   rewrite A.rel_ren;eapply regular;[exact mm|field ff|field ff| |exact old0|exact reg|eapply change_source;[exact le|field ff]|eapply change_source;[exact ri|field ff]].
   eapply S.prior_value;[exact smaller|eapply right_equality;[exact le|apply ArithmeticBinaryConstructors.first_bound]].
 - intros H f mv E0 F0 a le ri old0 num.
   pose proof (mv _ data) as ff;rewrite S.fields_ren in ff. pose proof (mv _ m) as mm;rewrite A.cond_ren in mm.
   pose proof (mv _ ih) as smaller;rewrite ArithmeticInductionSyntax.before_rename,S.property_rename in smaller.
   rewrite A.rel_ren;eapply selected;[exact mm|field ff|field ff| |exact old0|exact num|eapply change_source;[exact le|field ff]|eapply change_source;[exact ri|field ff]].
   eapply S.prior_value;[exact smaller|eapply right_equality;[exact le|apply ArithmeticBinaryConstructors.first_bound]].
Defined.
Definition at_step G Q E (m:derives G (A.conditions Q)) (ih:derives G (ArithmeticInductionSyntax.before (S.property Q) E)):
 derives G (S.at_code Q E).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 6 (A.box Q) G _ m) as mm;unfold raise in mm;rewrite A.cond_ren in mm.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 6 (A.box Q) G _ ih) as pp;unfold raise in pp;rewrite ArithmeticInductionSyntax.before_rename,S.property_rename in pp.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply step;[apply under;exact mm|apply under;exact pp|apply here].
Defined.
Definition all G Q (m:derives G (A.conditions Q)):derives G (All (S.property Q)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply S.at_bounded|].
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite A.cond_ren in mm.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact mm|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun B=>derives C B) _ _ (S.past_property Q)) end;apply here.
Defined.
Definition through G Q E k w F X Z v (m:derives G (A.conditions Q)) (g:derives G (S.fields Q E k w F X Z v)):
 derives G (rel Q (Succ k) v X Z).
Proof. pose proof (all_elim G _ E (all G Q m)) as h;rewrite S.property_inst in h;exact (S.use_at _ _ _ _ _ _ _ _ _ h g). Defined.
Definition binder G Q E k w F X Z v (m:derives G (A.conditions Q)) (g:derives G (S.fields Q E k w F X Z v))
 (left:derives G (Le (ext X (var Zero)) (A.width Q))) (right:derives G (Le (ext Z (var Zero)) (A.width Q)))
 (z:derives G (V.number Q Zero Zero)):derives G (rel Q (Succ k) v (ext X (var Zero)) (ext Z (var Zero))).
Proof. eapply L.fresh;[exact m|field g|eapply arg_bound;field g|exact left|exact right|exact (through _ _ _ _ _ _ _ _ _ m g)|exact z]. Defined.
End ArithmeticFusedIndexedNestedLift.
Print Assumptions ArithmeticFusedIndexedNestedLift.through.
Print Assumptions ArithmeticFusedIndexedNestedLift.binder.
