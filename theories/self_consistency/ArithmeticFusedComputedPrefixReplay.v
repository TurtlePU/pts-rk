(** A computed argument can be replayed across a retained prefix and a
    future insertion inside that prefix. The root insertion table is built
    for their sum and the two literal shifts are composed at that table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
  ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport
  ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
  ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticFixedOriginInterpretation
  ArithmeticFusedFutureEntry ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedEntries ArithmeticFusedFutureInsertions
  ArithmeticFusedFutureInsertionEnvelope ArithmeticFusedFutureInsertionFixed ArithmeticOffsetContextData ArithmeticNumericSlack.
Module ArithmeticFusedComputedPrefixReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation wp := ArithmeticFusedFutureGuardedWorld.Parameters.
Local Abbreviation valid := ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation world := ArithmeticFusedFutureGuardedWorld.world.
Local Abbreviation guard := ArithmeticFusedFutureGuardedWorld.guard.
Local Abbreviation possible := ArithmeticFusedFutureGuardedWorld.possible.
Local Abbreviation all_worlds := ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation anchor := ArithmeticFusedFutureGuardedEntries.root_data.
Local Abbreviation data := ArithmeticFusedFutureInsertionFixed.data.
Local Abbreviation table_at := ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation sh := ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc := ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation ty P := (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout P)).
Local Abbreviation band := ArithmeticFusedFutureInsertionEnvelope.band.
Local Abbreviation seed := ArithmeticFixedOriginInterpretation.seed.
Local Ltac field H := first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].

Definition combine G P root reach price n D a X t A d I k Y y B
  (parts : derives G (data P n D a X d I k Y))
  (principal : derives G (guard (wp P root reach price) (Add a d) n Zero Y))
  (term_shift : derives G (sh P Zero (Add a d) t y)) (type_shift : derives G (sh P Zero (Add a d) A B))
  (prior : derives G (all_worlds (wp P root reach price) n D t A)) :
  derives G (ty P (Add (Add n a) d) Y y B).
Proof.
  pose proof (renaming _ _ S parts) as hp;rewrite ArithmeticFusedFutureInsertionFixed.data_ren in hp.
  pose proof (renaming _ _ S principal) as hg;rewrite ArithmeticFusedFutureGuardedWorld.guard_ren in hg.
  pose proof (renaming _ _ S term_shift) as ht;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ht.
  pose proof (renaming _ _ S type_shift) as ha;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ha.
  pose proof (renaming _ _ S prior) as ih;rewrite ArithmeticFusedFutureGuardedWorld.all_ren in ih.
  eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P (Add a d) ltac:(field parts) ltac:(field parts))|].
  unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
  pose (Q:=rename_parameters S P).
  match goal with |- derives ?J _ =>
    pose proof (and_right _ _ _ (here _ _) : derives J (valid (table_at Q (Add (shift_term a) (shift_term d)) (Var 0)))) as actual;
    pose proof (ArithmeticFusedFutureInsertionFixed.root J Q (shift_term n) (shift_term D) (shift_term a) (shift_term X)
      (shift_term d) (shift_term I) (shift_term k) (shift_term Y) (Var 0) (under _ _ _ hp) actual) as inserted end.
  eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticFusedFutureGuardedWorld.use _
    (wp Q (shift_term root) (shift_term reach) (shift_term price)) (shift_term n) (shift_term D) (shift_term t) (shift_term A)
    (Add (shift_term a) (shift_term d)) (Var 0) Zero (shift_term Y) (shift_term y) (shift_term B));[apply under;exact ih|]].
  - split;[apply symmetry,ArithmeticAdditionAssociativity.associative|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
  - apply and_intro;[|apply and_intro;apply under;assumption]. apply and_intro;[apply under;exact hg|].
    unfold ArithmeticFusedFutureInsertions.world;apply and_intro;[exact (ArithmeticTypingOffsetSetup.insertion_model _ _ actual)|].
    apply and_intro;[apply under;field hp|apply and_intro;[eapply and_left;apply here|apply and_intro;[exact inserted|]]].
    assert (child_world:derives _ (ArithmeticFusedFutureInsertions.world Q (shift_term d) (shift_term I)
      (Add (shift_term n) (shift_term a)) (shift_term X) (shift_term k) (shift_term Y))) by (apply under;field hp).
    eapply ArithmeticFactTransport.transport;[|field child_world].
    split;[apply ArithmeticAdditionAssociativity.associative|split;[apply eq_reflexivity|exact tt]].
Defined.

Definition at_insertion G P root input output price n D a X t A u V d I k Y y B
  (prefix : derives G (anchor P n D a X output))
  (origin : derives G (Le root n)) (credit : derives G (Le (Add a output) input))
  (subject_scope : derives G (sc P n t)) (classifier_scope : derives G (sc P n A))
  (subject_offset : derives G (sh P Zero a t u)) (classifier_offset : derives G (sh P Zero a A V))
  (prior : derives G (all_worlds (wp P root input price) n D t A))
  (cutoff : derives G (Le k a))
  (request : derives G (possible (wp P root output price) (Add n a) X u V d I k Y y B)) :
  derives G (ty P (Add (Add n a) d) Y y B).
Proof.
  pose proof (and_left _ _ _ request) as w. pose proof (and_left _ _ _ w) as g.
  assert (within : derives G (Le (Add a d) (Add a output))) by (apply ArithmeticAdditionOrder.right_monotone;field g).
  assert (fits : derives G (Le (Add a d) (amount P))) by (eapply transitive;[exact within|field prefix]).
  assert (combined_band : derives G (band (seed P) (Add a d) Y)).
  { eapply ArithmeticFusedFutureInsertionEnvelope.widen with (k:=Add d k);[|field g].
    eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionOrder.right_monotone;exact cutoff]. }
  eapply (combine G P root input price n D a X t A d I k Y y B).
  - unfold ArithmeticFusedFutureInsertionFixed.data;repeat first [field prefix|exact fits|exact cutoff|field w|apply and_intro].
    eapply ArithmeticFusedFutureInsertionEnvelope.enclose;[|exact combined_band].
    eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone;exact fits|].
    field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ g))).
  - unfold ArithmeticFusedFutureGuardedWorld.guard;apply and_intro.
    + eapply left_equality;[apply symmetry;apply arithmetic,addition_zero|exact origin].
    + apply and_intro;[eapply transitive;[exact within|exact credit]|apply and_intro;[|field g]].
      eapply ArithmeticFusedFutureInsertionEnvelope.widen;[eapply right_equality;[apply symmetry;apply arithmetic,addition_zero|apply reflexive]|exact combined_band].
  - eapply ArithmeticFusedFutureInsertionFixed.term_image;[field prefix|exact subject_scope|exact cutoff|exact fits|exact subject_offset|field request].
  - eapply ArithmeticFusedFutureInsertionFixed.term_image;[field prefix|exact classifier_scope|exact cutoff|exact fits|exact classifier_offset|field request].
  - exact prior.
Defined.
(** When the computation starts at the physical root, its world guard
    derives the cutoff inequality for every request in the quantified block. *)
Definition at_root G P n D a X e price t A u V
  (prefix : derives G (anchor P n D a X e))
  (st : derives G (sc P n t)) (sa : derives G (sc P n A))
  (ot : derives G (sh P Zero a t u)) (oa : derives G (sh P Zero a A V))
  (prior : derives G (all_worlds (wp P n (Add a e) price) n D t A)) :
  derives G (all_worlds (wp P n e price) (Add n a) X u V).
Proof.
  pose (box:=ArithmeticFusedFutureInsertions.box P).
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ prefix) as pre.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ st) as hst.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ sa) as hsa.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ ot) as hot.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ oa) as hoa.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ prior) as ih.
  unfold ArithmeticQuantifierBlocks.raise in *.
  rewrite ArithmeticFusedFutureGuardedEntries.root_ren in pre.
  rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in hst,hsa.
  rewrite ArithmeticTypingOffsetOrigin.offset_rename in hot,hoa.
  rewrite ArithmeticFusedFutureGuardedWorld.all_ren in ih.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply (at_insertion _ (up_parameters 6 P) (up 6 n) (up 6 (Add a e)) (up 6 e)
    (up 6 price) (up 6 n) (up 6 D) (up 6 a) (up 6 X) (up 6 t) (up 6 A) (up 6 u) (up 6 V));
    [apply under;exact pre|apply reflexive|apply reflexive|apply under;exact hst|apply under;exact hsa
    |apply under;exact hot|apply under;exact hoa|apply under;exact ih| |apply here].
  eapply (ArithmeticFusedFutureGuardedEntries.cancel _ (up 6 n)).
  do 3 eapply and_left;apply here.
Defined.
Definition later_root G P r l e price n D t A (order:derives G (Le r l))
  (prior:derives G (all_worlds (wp P r e price) n D t A)) :
  derives G (all_worlds (wp P l e price) n D t A).
Proof.
  pose (box:=ArithmeticFusedFutureInsertions.box P).
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ order) as le.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 6 box G _ prior) as ih.
  unfold raise in ih;rewrite ArithmeticFusedFutureGuardedWorld.all_ren in ih.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply (ArithmeticFusedFutureGuardedWorld.use _ (wp (up_parameters 6 P) (up 6 r) (up 6 e) (up 6 price))
    (up 6 n) (up 6 D) (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3));[apply under;exact ih|].
  match goal with |- derives (?query :: ?J) _ => pose proof (here J query) as ask end.
  pose proof (and_left _ _ _ ask) as w. pose proof (and_left _ _ _ w) as g.
  apply and_intro;[apply and_intro;[apply and_intro;[|exact (and_right _ _ _ g)]|exact (and_right _ _ _ w)]|exact (and_right _ _ _ ask)].
  eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,under;exact le|field g].
Defined.
End ArithmeticFusedComputedPrefixReplay.
Print Assumptions ArithmeticFusedComputedPrefixReplay.at_insertion.
Print Assumptions ArithmeticFusedComputedPrefixReplay.at_root.
