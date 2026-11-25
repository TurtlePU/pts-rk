(** Rebase a computed value's future at a genuine typed prefix. Only the
    unspent part of the original horizon is transferred. A fresh insertion
    graph is constructed at the shorter amount and all other tables are the
    same original finite observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetLookupSyntax ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureTyping ArithmeticFusedFutureOffsetComposition ArithmeticFusedFuturePrefixComposition.
Module ArithmeticFusedFutureRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module F:=ArithmeticFusedFutureTyping.ArithmeticFusedFutureTyping.
Module O:=ArithmeticFusedFutureOffsetComposition.ArithmeticFusedFutureOffsetComposition.
Module C:=ArithmeticFusedFuturePrefixComposition.ArithmeticFusedFuturePrefixComposition.
Module R:=ArithmeticTypingOffsetReamount.ArithmeticTypingOffsetReamount.
Local Abbreviation ctx P0 n D:=(ArithmeticCheckerFacts.fact (P.scope_table P0) (Succ (P.scope_bound P0)) ArithmeticCheckerProgram.Context [n;D]).
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition anchor P0 n D d X h:=And (ArithmeticTypingOffsetSetup.conditions P0) (And (ctx P0 n D) (And (ctx P0 (Add n d) X)
 (And (C.middle P0 D X d) (Le (Add d h) (P.amount P0))))).
Definition value P0 J n D d X h t A u V:=And (anchor P0 n D d X h)
 (And (O.start (P.substitutions P0) n (Add n d) d t u) (And (O.start (P.substitutions P0) n (Add n d) d A V)
 (F.all_prefixes P0 J n D t A))).
Lemma anchor_ren P0 n D d X h f:rename_formula f (anchor P0 n D d X h)=anchor (P.rename_parameters f P0) (rn f n) (rn f D) (rn f d) (rn f X) (rn f h).
Proof. unfold anchor,C.middle;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!ArithmeticCheckerFacts.fact_rename,ArithmeticOffsetLookupSyntax.mapped_rename;reflexivity. Qed.
Lemma value_ren P0 J n D d X h t A u V f:rename_formula f (value P0 J n D d X h t A u V)=value (P.rename_parameters f P0) (nr f J)
 (rn f n) (rn f D) (rn f d) (rn f X) (rn f h) (rn f t) (rn f A) (rn f u) (rn f V).
Proof. unfold value;cbn [rename_formula];rewrite anchor_ren,!O.start_ren,F.all_ren;reflexivity. Qed.
Definition evaluate G P0 J n D d X h t A u V I e Y z Z (H:derives G (value P0 J n D d X h t A u V))
 (W:derives G (F.possible (R.at_amount P0 h I) (Add n d) X u V e Y z Z)):derives G (ArithmeticTypedEnvironmentSyntax.typing J (Add (Add n d) e) Y z Z).
Proof.
 pose proof (and_left _ _ _ H) as r;assert (m:derives G (ArithmeticTypingOffsetSetup.conditions P0)) by (field r).
 assert (b:derives G (Le (Add d e) (P.amount P0))) by (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact (and_left _ _ _ W)|field r]).
 pose proof (transitive _ _ _ _ b (ArithmeticTypingOffsetModels.amount_input_bound _ _ m)) as a.
 assert (s:derives G (F.support P0 J n D t A (Add d e) z Z)).
 { pose proof (and_left _ _ _ (and_right _ _ _ H)) as t0;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as t1.
   apply and_intro;[field t0|apply and_intro;[field t1|apply and_intro;[|apply and_intro;[|field H]]]];
   first [eapply (O.compose _ _ _ _ _ _ _ _ _ t0 a);field W|eapply (O.compose _ _ _ _ _ _ _ _ _ t1 a);field W]. }
 pose proof (C.join _ P0 n D d X e Y m ltac:(field r) ltac:(field r) a ltac:(field r) ltac:(field W)) as tail.
 pose proof (F.use _ P0 J n D t A (Add d e) Y z Z s b ltac:(field W) tail) as out.
 eapply ArithmeticFactTransport.transport;[|exact out];split;[apply symmetry,ArithmeticAdditionAssociativity.associative|do 3 (split;[apply eq_reflexivity|]);exact tt].
Defined.
Definition future G P0 J n D d X h t A u V I (H:derives G (value P0 J n D d X h t A u V)):
 derives G (F.all_prefixes (R.at_amount P0 h I) J (Add n d) X u V).
Proof. pose (b:=F.box (R.at_amount P0 h I));pose proof (push 4 b G _ H) as HH;unfold raise in HH;rewrite value_ren in HH.
 apply introduce,imp_intro;eapply (evaluate _ (P.up_parameters 4 P0) (ArithmeticHereditaryNormalSetup.up_parameters 4 J) (up 4 n) (up 4 D) (up 4 d)
 (up 4 X) (up 4 h) (up 4 t) (up 4 A) (up 4 u) (up 4 V) (up 4 I) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact HH|apply here]. Defined.
Definition construct G P0 J n D d X h t A u V Y0 (H:derives G (value P0 J n D d X h t A u V))
 (then_:forall J' f,mv G J' f->forall I,derives J' (ArithmeticTypingOffsetSetup.conditions (R.at_amount (P.rename_parameters f P0) (rn f h) I))->
 derives J' (F.all_prefixes (R.at_amount (P.rename_parameters f P0) (rn f h) I) (nr f J) (rn f (Add n d)) (rn f X) (rn f u) (rn f V))->derives J' (rename_formula f Y0)):derives G Y0.
Proof. pose proof (and_left _ _ _ H) as a;pose proof (renaming _ _ Datatypes.S H) as HH;rewrite value_ren in HH.
 eapply ex_elim;[exact (R.construct G P0 h ltac:(field a) (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G d h) ltac:(field a)))|].
 eapply (then_ _ Datatypes.S);[intros K MK;apply under,renaming;exact MK|eapply and_right;apply here|eapply future;apply under;exact HH].
Defined.
End ArithmeticFusedFutureRebase.
Print Assumptions ArithmeticFusedFutureRebase.construct.
