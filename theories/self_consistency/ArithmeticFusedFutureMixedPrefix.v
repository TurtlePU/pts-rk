(** A retained-binder insertion inside the physical gap and a physical prefix
    transport all original lookups to the complete extended context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionAssociativity
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticIndexOffset ArithmeticLookupScope ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetLookupSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticFusedFutureOffsetComposition ArithmeticFusedFutureMixedComposition ArithmeticAdditionOrder.
Module ArithmeticFusedFutureMixedPrefix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation scope P:=(scope_bound P).
Local Abbreviation table P:=(scope_table P).
Local Abbreviation sub:=substitutions.
Local Abbreviation src P:=(U.source_bound (sub P)).
Local Abbreviation out P:=(ArithmeticOffsetSubstitutionSyntax.offset (sub P) Zero).
Local Abbreviation ctx P n X:=(ArithmeticCheckerFacts.fact (table P) (Succ (scope P)) Context [n;X]).
Local Abbreviation get P X i a:=(ArithmeticCheckerFacts.fact (table P) (Succ (scope P)) Lookup [X;i;a]).
Local Abbreviation endget P X i a:=(ArithmeticCheckerFacts.fact (out_original P) (Succ (out_bound P)) Lookup [X;i;a]).
Local Abbreviation sc P n t:=(ArithmeticCheckerFacts.fact (U.source_table (sub P)) (Succ (src P)) Scope [n;t]).
Local Abbreviation shifted:=ArithmeticTypedOffsetPrefix.mapped.
Local Abbreviation state:=ArithmeticTypedOffsetPrefix.state.
Definition middle P D X d:=ArithmeticOffsetLookupSyntax.mapped (sub P) (scope P) (table P) (scope P) (table P) D X Zero d.
Definition ready P n D d X e Y k:=And (ArithmeticTypingOffsetSetup.conditions P) (And (ctx P n D) (And (ctx P (Add n d) X)
 (And (Le (Add d e) (src P)) (And (middle P D X d) (And (Le k d) (ArithmeticOffsetLookupSyntax.mapped (sub P) (scope P) (table P) (out_bound P) (out_original P) X Y k e)))))).
Lemma ready_ren P n D d X e Y k f:rename_formula f (ready P n D d X e Y k)=ready (rename_parameters f P) (rename_term f n) (rename_term f D)
 (rename_term f d) (rename_term f X) (rename_term f e) (rename_term f Y) (rename_term f k).
Proof. unfold ready,middle,shifted;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!ArithmeticCheckerFacts.fact_rename,!ArithmeticOffsetLookupSyntax.mapped_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition scoped G P n X i a (H:derives G (ArithmeticTypingOffsetSetup.conditions P)) (C:derives G (ctx P n X)) (T:derives G (get P X i a)):derives G (sc P n a).
Proof. eapply ArithmeticLookupScope.scope_lookup;[exact (ArithmeticTypingOffsetModels.scope_input_capacity _ _ H)|exact (ArithmeticTypingOffsetModels.scope_original _ _ H)|
 exact (U.source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ H))|exact C|exact T]. Defined.
Definition via G P n D d X e Y k i a j b z (H:derives G (ready P n D d X e Y k)) (T:derives G (get P D i a)) (I:derives G (ArithmeticIndexOffset.offset Zero (Add d e) i j))
 (B:derives G (out P (Add d e) a b)) (Z:derives G (out P d a z)):derives G (endget P Y j b).
Proof.
 assert (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (field H). assert (bd:derives G (Le (Add d e) (src P))) by (field H).
 assert (db:derives G (Le d (src P))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact bd]).
 assert (eb:derives G (Le e (src P))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact bd]).
 assert (id:derives G (ArithmeticIndexOffset.offset Zero d i (Add i d))) by (apply or_right,and_intro;[apply zero|apply eq_reflexivity]).
 pose proof (ArithmeticOffsetLookupSyntax.use_map _ (sub P) (scope P) (table P) (scope P) (table P) D X Zero d i a (Add i d) z ltac:(field H) db T id Z) as mid.
 assert (go:derives G (ArithmeticFusedFutureMixedComposition.data (sub P) n Zero k d e a z)).
 { unfold ArithmeticFusedFutureMixedComposition.data;repeat first [exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|exact (scoped _ P n D i a M ltac:(field H) T)|apply zero|
   solve [eapply right_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|field H]]|exact bd|exact Z|apply and_intro]. }
 pose proof (ArithmeticFusedFutureMixedComposition.recover _ _ _ _ _ _ _ _ _ _ go (scoped _ P (Add n d) X (Add i d) z M ltac:(field H) mid) B) as tail.
 assert (ij:derives G (ArithmeticIndexOffset.offset k e (Add i d) j)).
 { apply or_right,and_intro;[eapply transitive;[field H|apply ArithmeticDigitBounds.extend_left]|eapply ArithmeticEquality.transitivity;[exact (ArithmeticIndexOffset.above_value G Zero (Add d e) i j (zero _ _) I)|apply symmetry,ArithmeticAdditionAssociativity.associative]]. }
 exact (ArithmeticOffsetLookupSyntax.use_map _ (sub P) (scope P) (table P) (out_bound P) (out_original P) X Y k e (Add i d) z j b ltac:(field H) eb mid ij tail).
Defined.
Definition point G P n D d X e Y k i a j b (H:derives G (ready P n D d X e Y k)) (T:derives G (get P D i a)) (I:derives G (ArithmeticIndexOffset.offset Zero (Add d e) i j))
 (B:derives G (out P (Add d e) a b)):derives G (endget P Y j b).
Proof. assert (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (field H).
 pose proof (renaming _ _ Datatypes.S H) as HH;rewrite ready_ren in HH. pose proof (renaming _ _ Datatypes.S T) as TT;rewrite ArithmeticCheckerFacts.fact_rename in TT.
 pose proof (renaming _ _ Datatypes.S I) as II;rewrite ArithmeticIndexOffset.offset_rename in II. pose proof (renaming _ _ Datatypes.S B) as BB;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in BB.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ (sub P) n Zero d a (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)
 (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ d e) ltac:(field H)) (zero _ _) (scoped _ P n D i a M ltac:(field H) T))|].
 unfold shift_formula;rewrite ArithmeticCheckerFacts.fact_rename;eapply (via _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term d)
 (shift_term X) (shift_term e) (shift_term Y) (shift_term k) (shift_term i) (shift_term a) (shift_term j) (shift_term b) (Var 0));[apply under;exact HH|apply under;exact TT|apply under;exact II|apply under;exact BB|eapply and_right;apply here]. Defined.
Definition mapped G P n D d X e Y k (H:derives G (ready P n D d X e Y k)):derives G (shifted P D Y (Add d e)).
Proof.
 pose (b:=ArithmeticOffsetLookupSyntax.bound (sub P) (scope P));pose proof (push 4 b G _ H) as HH;unfold raise in HH;rewrite ready_ren in HH.
 apply introduce,imp_intro,imp_intro,imp_intro;eapply (point _ (up_parameters 4 P) (up 4 n) (up 4 D) (up 4 d) (up 4 X) (up 4 e) (up 4 Y) (up 4 k) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under;exact HH|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticFusedFutureMixedPrefix.
Print Assumptions ArithmeticFusedFutureMixedPrefix.mapped.
