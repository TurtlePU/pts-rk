(** A physical prefix maps a variable lookup back into the scope table.
    An arbitrary terminal insertion can therefore use the same dependent
    classifier, including when its cutoff lies beyond the physical prefix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticTreeDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticFactTransport ArithmeticSourceModelWitnesses
  ArithmeticOffsetSubstitutionSetup ArithmeticOffsetLookupSyntax ArithmeticOffsetContextInvariant
  ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticIndexOffset ArithmeticIndexOffsetBinder
  ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations
  ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetLeaves ArithmeticAuxiliaryTypingConstructors
  ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureAnchor ArithmeticFusedFutureGuardedWorld
  ArithmeticFusedFutureInsertionBinder ArithmeticFusedPathSort.
Module ArithmeticFusedPhysicalVariable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module O:=ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation var:=(unary StructuralCodes.TVar).
Local Abbreviation rn:=rename_term.
Local Abbreviation obs P:=(ArithmeticOffsetSubstitutionSetup.offset_syntax (Q.substitutions P)).
Local Abbreviation num P a i:=(fact (obs P) (Succ (Q.offset_bound P)) Natural [a;i]).
Local Abbreviation lookup P D i A:=(fact (Q.scope_table P) (Succ (Q.scope_bound P)) Lookup [D;i;A]).
Local Abbreviation ty P:=(ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout P)).
Local Abbreviation pre:=ArithmeticFusedFutureAnchor.start.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let Z:=constr:(and_right _ _ _ H) in field Z].
Local Ltac carried move H law:=let z:=fresh in pose proof (move _ H) as z;rewrite law in z;exact z.

Definition witness P n D t A a i:=
  And (Eq t (var a)) (And (num P a i) (And (lookup P D i A) (Le (Succ i) n))).
Lemma witness_ren P n D t A a i f:rename_formula f (witness P n D t A a i)=
  witness (Q.rename_parameters f P) (rn f n) (rn f D) (rn f t) (rn f A) (rn f a) (rn f i).
Proof. unfold witness;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.

Definition image G P k d t a i u F (m:derives G (valid P)) (literal:derives G (Eq t (var a)))
  (index:derives G (num P a i)) (shifted:derives G (off P k d t u))
  (use:forall J f b j,ArithmeticSourceModelWitnesses.extends G J f ->
    derives J (Eq (rn f u) (var b)) -> derives J (num (Q.rename_parameters f P) b j) ->
    derives J (ArithmeticIndexOffset.offset (rn f k) (rn f d) (rn f i) j) -> derives J (rename_formula f F)) : derives G F.
Proof.
  assert (sh:derives G (off P k d (var a) u)).
  { eapply ArithmeticFactTransport.transport;[|exact shifted].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact literal|split;[apply eq_reflexivity|exact tt]]]]. }
  pose proof (ArithmeticOffsetShiftIndexView.variable_view G _ _ _ k d a i u (O.offset_original _ _ m) (O.offset_model _ _ m) index sh) as v.
  eapply (eliminate 2 (Q.offset_bound P));[|exact v]. unfold raise.
  match goal with |- derives (?h::?J) _ => pose proof (here J h) as hv;
    eapply (use _ _ (Var 1) (Var 0) (ArithmeticSourceModelWitnesses.under_block 2 G (Q.offset_bound P) h));field hv end.
Defined.
Definition index_bound G k d i j n (h:derives G (Le (Succ i) n)) (ij:derives G (ArithmeticIndexOffset.offset k d i j)):
  derives G (Le (Succ j) (Add n d)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticIndexOffsetBinder.output_bound _ _ _ _ _ ij)|].
  eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.monotone;[exact h|apply reflexive]]. Defined.

Definition terminal_at G P n D t A a i d I k Y y B (m:derives G (valid (W.core P)))
  (h:derives G (witness (W.core P) n D t A a i)) (ask:derives G (W.possible P n D t A d I k Y y B)):
  derives G (ty (W.core P) (Add n d) Y y B).
Proof.
  eapply (image _ (W.core P) k d t a i y);[exact m|field h|field h|field ask|].
  intros J f b j mv eq numj ij. rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
  pose proof (mv _ ask) as rq;rewrite W.possible_ren in rq.
  pose proof (mv _ h) as wh;rewrite witness_ren in wh.
  pose proof (mv _ m) as mo;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mo.
  pose (q:=ArithmeticTypingOffsetReamount.at_amount (W.core (W.ren f P)) (rn f d) (rn f I)).
  pose proof (and_right _ _ _ (and_left _ _ _ rq)) as w.
  pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ mo w) as mq.
  pose proof (ArithmeticOffsetContextInvariant.valid J (Q.contexts q) (rn f I) (rn f n) (rn f D) (rn f k) (rn f Y)
    (ArithmeticTypingOffsetSetup.insertion_model _ q mq) (ArithmeticTypingOffsetSetup.context_conditions _ q mq) ltac:(field w)) as env.
  eapply ArithmeticTypingOffsetLeaves.values_transport;[exact eq|apply eq_reflexivity|].
  eapply (ArithmeticAuxiliaryTypingConstructors.variable J (Q.out_bound q) (Q.out_aux_bound q) (Q.out_original q) (Q.out_aux q) _ _ b j);
    [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ q mq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ q mq)|field w
    |exact (O.offset_syntax_fact _ q Natural [b;j] mq numj)| |eapply index_bound;[field wh|exact ij]|].
  - eapply (ArithmeticOffsetLookupSyntax.use_map _ (Q.substitutions q) (Q.scope_bound q) (Q.scope_table q)
      (Q.out_bound q) (Q.out_original q) (rn f D) (rn f Y) (rn f k) (rn f d) (rn f i) (rn f A) j (rn f B));
      [field env|exact (ArithmeticTypingOffsetModels.amount_input_bound _ q mq)|field wh|exact ij|field rq].
  - eapply ArithmeticTypingOffsetLeaves.values_bound;[exact eq|apply eq_reflexivity|].
    exact (ArithmeticFusedPathSort.head J (W.ren f P) (rn f n) (rn f D) (rn f t) (rn f A) (rn f d) (rn f I) (rn f k) (rn f Y) (rn f y) (rn f B) mo rq).
Defined.
Definition terminal G P n D t A a i (m:derives G (valid (W.core P))) (h:derives G (witness (W.core P) n D t A a i)):
  derives G (W.all P n D t A).
Proof. apply introduce,imp_intro.
  eapply (terminal_at _ (W.up0 6 P) (up 6 n) (up 6 D) (up 6 t) (up 6 A) (up 6 a) (up 6 i)
    (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[| |apply here].
  - pose proof (push 6 (ArithmeticFusedFutureInsertions.box (W.core P)) G _ m) as mm;unfold raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm;apply under;exact mm.
  - pose proof (push 6 (ArithmeticFusedFutureInsertions.box (W.core P)) G _ h) as hh;unfold raise in hh;rewrite witness_ren in hh;apply under;exact hh.
Defined.

Definition after_prefix G P r n D t A a i p X e m data u V
  (typed:derives G (pre P n D p X e data)) (h:derives G (witness P n D t A a i))
  (su:derives G (off P Zero p t u)) (sv:derives G (off P Zero p A V)):
  derives G (W.all (W.Parameters P r e m) (Add n p) X u V).
Proof.
  pose proof (and_left _ _ _ typed) as mo.
  eapply (image _ P Zero p t a i u);[exact mo|field h|field h|exact su|].
  intros J f b j mv eq numj ij. rewrite W.all_ren.
  pose proof (mv _ typed) as tp;rewrite ArithmeticFusedFutureAnchor.start_ren in tp.
  pose proof (ArithmeticFusedFutureAnchor.construct _ _ _ _ _ _ _ _ tp) as mid.
  pose proof (mv _ h) as wh;rewrite witness_ren in wh.
  pose (q:=Q.rename_parameters f P). pose proof (and_left _ _ _ tp) as mq.
  eapply (terminal _ (W.Parameters q (rn f r) (rn f e) (rn f m)) _ _ _ _ b j);[exact mq|].
  apply and_intro;[exact eq|apply and_intro;[exact numj|apply and_intro;[|eapply index_bound;[field wh|exact ij]]]].
  eapply (ArithmeticOffsetLookupSyntax.use_map _ (Q.substitutions q) (Q.scope_bound q) (Q.scope_table q)
    (Q.scope_bound q) (Q.scope_table q) (rn f D) (rn f X) Zero (rn f p) (rn f i) (rn f A) j (rn f V));
    [field mid| |field wh|exact ij|carried mv sv ArithmeticTypingOffsetOrigin.offset_rename].
  eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
  eapply transitive;[field tp|exact (ArithmeticTypingOffsetModels.amount_input_bound _ q mq)].
Defined.
Definition from_original G P r n D a A p X e m data u V
  (typed:derives G (pre P n D p X e data)) (source:derives G (ArithmeticTypingOffsetOrigin.origin P n D (var a) A))
  (su:derives G (off P Zero p (var a) u)) (sv:derives G (off P Zero p A V)):
  derives G (W.all (W.Parameters P r e m) (Add n p) X u V).
Proof.
  pose (B:=Q.src_bound P). pose (R:=Q.src_original P). pose (T:=Q.src_aux P).
  eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G StructuralCodes.TVar B R (Succ B) T (Succ B)
    n D a A (ArithmeticTypingOffsetSetup.source_auxiliary _ _ (and_left _ _ _ typed)) source)].
  split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite W.all_ren.
  pose (q:=Q.up_parameters 5 P). pose (f:=fun j=>5+j).
  match goal with |-derives (?h::?J) _=>
    pose (mv:=ArithmeticSourceModelWitnesses.under_block 5 G B h);
    let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in let xs:=constr:([n;D;var a;A]) in
    let arg:=constr:(ArithmeticRelativeHornArguments.argument (h::J) rule R (Succ B) T (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
      [Var 0;Var 1;var (Var 2);Var 4] xs) in
    pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as ed;
    pose proof (arg 2 eq_refl (here _ _)) as et;pose proof (arg 3 eq_refl (here _ _)) as ea;
    let row:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs) in
    pose proof (and_left _ _ _ (ArithmeticRelativeHornArguments.tests (h::J) rule R (Succ B) T (Succ B) row (here _ _))) as scope;
    pose proof (ArithmeticRelativeHornArguments.external_premise (h::J) rule R (Succ B) T (Succ B) row 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as index;
    pose proof (ArithmeticRelativeHornArguments.external_premise (h::J) rule R (Succ B) T (Succ B) row 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as lookup0 end.
  pose proof (mv _ typed) as tp;rewrite ArithmeticFusedFutureAnchor.start_ren in tp.
  pose proof (and_left _ _ _ tp) as mq.
  eapply (after_prefix _ q (up 5 r) (up 5 n) (up 5 D) (up 5 (var a)) (up 5 A) (Var 2) (Var 3)
    (up 5 p) (up 5 X) (up 5 e) (up 5 m) (up 5 data) (up 5 u) (up 5 V));
    [exact tp| |carried mv su ArithmeticTypingOffsetOrigin.offset_rename|carried mv sv ArithmeticTypingOffsetOrigin.offset_rename].
  apply and_intro;[apply symmetry;exact et|apply and_intro;[exact (O.old_offset_fact _ q Natural [Var 2;Var 3] mq index)|]].
  apply and_intro;[|eapply right_equality;[exact en|exact scope]].
  eapply (ArithmeticTypingOffsetModels.old_scope_fact _ q Lookup [up 5 D;Var 3;up 5 A] mq).
  eapply ArithmeticFactTransport.transport;[|exact lookup0];split;[exact ed|split;[apply eq_reflexivity|split;[exact ea|exact tt]]].
Defined.
End ArithmeticFusedPhysicalVariable.
Print Assumptions ArithmeticFusedPhysicalVariable.terminal_at.
Print Assumptions ArithmeticFusedPhysicalVariable.after_prefix.
Print Assumptions ArithmeticFusedPhysicalVariable.from_original.
