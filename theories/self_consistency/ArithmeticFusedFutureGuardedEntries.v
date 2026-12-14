(** Original entries are stable below the retained binders, and a zero-cutoff virtual query follows by choosing its actual insertion table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticTypingOffset ArithmeticAuxiliaryTypingConstructors ArithmeticOffsetContextInvariant ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup ArithmeticIndexOffset ArithmeticIndexOffsetBinder ArithmeticModelCarrier ArithmeticOffsetSubstitutionCarrier ArithmeticAdditionOrder ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftIndexSyntax ArithmeticTreeCodes ArithmeticFixedOriginInterpretation ArithmeticFixedOriginOperations ArithmeticFixedOriginSyntax ArithmeticTypedOffsetPrefix ArithmeticOffsetContextConstructors ArithmeticFusedFutureMixedComposition ArithmeticFusedFutureMixedPrefix ArithmeticTypingOffsetTypeScope ArithmeticAdditionAssociativity ArithmeticTypedOffsetPrefix ArithmeticFusedFutureTyping ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionFixed ArithmeticFusedFutureInsertionEnvelope ArithmeticNumericSlack ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticAdditionCancellation.
Module ArithmeticFusedFutureGuardedEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation tr:=rename_term.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation w:=ArithmeticFusedFutureInsertions.world.
Local Abbreviation f:=ArithmeticFusedFutureInsertions.all.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation req:=ArithmeticFusedFutureInsertions.possible.
Local Abbreviation ext x a:=(binary GExtend x a).
Local Abbreviation sort a:=(unary TSort a).
Local Abbreviation ctx P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Local Abbreviation grd P g i:=(fact (src_original P) (Succ (src_bound P)) Natural [g;i]).
Local Abbreviation nf P n A:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation read P n A c:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;A;c;A]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].


Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module I:=ArithmeticFusedFutureInsertions.ArithmeticFusedFutureInsertions.
Module F:=ArithmeticFusedFutureInsertionFixed.ArithmeticFusedFutureInsertionFixed.
Module R:=ArithmeticFusedFutureInsertionEnvelope.ArithmeticFusedFutureInsertionEnvelope.
Local Abbreviation change:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation box:=I.box.
Local Abbreviation shrink P I0:=(change (W.core P) (W.reach P) I0).
Definition root_data P n D d X r:=And (valid P) (And (ctx P n D) (And (ctx P (Add n d) X)
 (And (ArithmeticFusedFutureMixedPrefix.middle P D X d) (Le (Add d r) (amount P))))).
Lemma root_ren P n D d X r g:rename_formula g (root_data P n D d X r)=root_data (rename_parameters g P) (tr g n) (tr g D) (tr g d) (tr g X) (tr g r).
Proof. unfold root_data,ArithmeticFusedFutureMixedPrefix.middle;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!fact_rename,ArithmeticOffsetLookupSyntax.mapped_rename;reflexivity. Qed.
Definition cancel G a k d (h:derives G (Le (Add a k) (Add a d))):derives G (Le k d).
Proof. eapply or_elim;[apply ArithmeticDiscreteOrder.compare|apply here|apply false_elim].
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[|apply under;exact h]. eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply here]. Defined.
Definition fixed_at G P n D d X r m e I0 k Y u V y B0
 (anchor:derives G (root_data P n D d X r)) (entry:derives G (ArithmeticFixedOriginSyntax.entry P n D d u V))
 (call:derives G (W.possible (W.Parameters P n r m) (Add n d) X u V e I0 k Y y B0)):derives G (ty (out P) (Add (Add n d) e) Y y B0).
Proof. pose proof (and_left _ _ _ call) as ww;pose proof (and_left _ _ _ ww) as gg.
 pose proof (cancel G n k d ltac:(field gg)) as kd.
 assert (span:derives G (Le (Add d e) (amount P))) by (eapply transitive;[apply ArithmeticAdditionOrder.monotone;[apply reflexive|field gg]|field anchor]).
 eapply (F.typed G P n D d X e I0 k Y u V);[|exact entry|field call|field call].
 unfold F.data;repeat first [field anchor|exact kd|exact span|field ww|apply and_intro].
 eapply R.enclose;[|field gg]. eapply transitive;[|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ gg)))].
 apply ArithmeticNumericSlack.ambient_monotone. eapply transitive;[|exact span].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionOrder.left_monotone;exact kd].
Defined.
Definition fixed G P n D d X r m u V (anchor:derives G (root_data P n D d X r)) (entry:derives G (ArithmeticFixedOriginSyntax.entry P n D d u V)):
 derives G (W.all (W.Parameters P n r m) (Add n d) X u V).
Proof. pose proof (push 6 (box P) G _ anchor) as a;unfold raise in a;rewrite root_ren in a.
 pose proof (push 6 (box P) G _ entry) as en;unfold raise in en;rewrite ArithmeticFixedOriginSyntax.entry_rename in en.
 apply introduce,imp_intro;eapply (fixed_at _ (up_parameters 6 P) (up 6 n) (up 6 D) (up 6 d) (up 6 X) (up 6 r) (up 6 m));[apply under;exact a|apply under;exact en|apply here].
Defined.
Definition origin P n D:=And (valid (W.core P)) (And (ctx (W.core P) n D) (And (Le (W.root P) n) (And (Le (W.reach P) (amount (W.core P))) (W.room P)))).
Lemma origin_ren P n D g:rename_formula g (origin P n D)=origin (W.ren g P) (tr g n) (tr g D).
Proof. unfold origin;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,fact_rename,W.room_ren;reflexivity. Qed.
Definition transcribe G P I0 n D t A d Y u V (h:derives G (origin P n D)) (a:derives G (ArithmeticFusedFutureTyping.possible (shrink P I0) n D t A d Y u V)):
 derives G (ArithmeticFusedFutureTyping.possible (W.core P) n D t A d Y u V).
Proof. apply and_intro;[eapply transitive;[field a|field h]|eapply and_right;exact a]. Defined.
Definition ordinary_at G P I0 n D t A d Y u V (h:derives G (origin P n D)) (strong:derives G (W.all P n D t A))
 (a:derives G (ArithmeticFusedFutureTyping.possible (shrink P I0) n D t A d Y u V)):
 derives G (ty (out (W.core P)) (Add n d) Y u V).
Proof. pose proof (transcribe G P I0 n D t A d Y u V h a) as old.
 pose proof (W.enter G P n d Zero Y ltac:(field h) (eq_reflexivity _ _) ltac:(field a) ltac:(field h) ltac:(field a)) as guard0.
 pose proof (renaming _ _ Datatypes.S guard0) as gg;rewrite W.guard_ren in gg.
 pose proof (renaming _ _ Datatypes.S h) as hh;rewrite origin_ren in hh.
 pose proof (renaming _ _ Datatypes.S old) as oo;rewrite ArithmeticFusedFutureTyping.possible_ren in oo.
 pose proof (renaming _ _ Datatypes.S strong) as ss;rewrite W.all_ren in ss.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G (W.core P) d ltac:(field h) ltac:(field old))|].
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (P':=W.ren Datatypes.S P).
 match goal with |-derives ?J _=>pose proof (I.realized J (W.core P') (shift_term n) (shift_term D) (shift_term t) (shift_term A) (shift_term d) (Var 0) (shift_term Y) (shift_term u) (shift_term V)
 ltac:(apply under;field hh) (under _ _ _ oo) ltac:(eapply and_left;apply here) ltac:(eapply and_right;apply here)) as real end.
 eapply (W.use _ P' _ _ _ _ _ (Var 0) Zero);[apply under;exact ss|apply and_intro;[apply and_intro;[apply under;exact gg|field real]|eapply and_right;exact real]].
Defined.
Definition ordinary G P I0 n D t A (h:derives G (origin P n D)) (strong:derives G (W.all P n D t A)):
 derives G (ArithmeticFusedFutureTyping.all_prefixes (shrink P I0) (out (W.core P)) n D t A).
Proof. pose (B0:=ArithmeticFusedFutureTyping.box (shrink P I0)).
 pose proof (push 4 B0 G _ h) as hh;unfold raise in hh;rewrite origin_ren in hh.
 pose proof (push 4 B0 G _ strong) as ss;unfold raise in ss;rewrite W.all_ren in ss.
 apply introduce,imp_intro;eapply (ordinary_at _ (W.up0 4 P) (up 4 I0));[apply under;exact hh|apply under;exact ss|apply here].
Defined.
End ArithmeticFusedFutureGuardedEntries.
Print Assumptions ArithmeticFusedFutureGuardedEntries.fixed.
Print Assumptions ArithmeticFusedFutureGuardedEntries.ordinary.
