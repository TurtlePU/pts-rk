(** Compose two typed prefixes through lookups at the middle context.
    The original finite source checker reads the intermediate lookup.
    The final context, code and well-formedness are the suffix's own facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionAssociativity
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticIndexOffset ArithmeticLookupScope ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetLookupSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticFusedFutureOffsetComposition.
Module ArithmeticFusedFuturePrefixComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module O:=ArithmeticFusedFutureOffsetComposition.ArithmeticFusedFutureOffsetComposition.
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
Definition ready P n D d X e Y:=And (ArithmeticTypingOffsetSetup.conditions P) (And (ctx P n D) (And (ctx P (Add n d) X)
 (And (Le (Add d e) (src P)) (And (middle P D X d) (shifted P X Y e))))).
Lemma ready_ren P n D d X e Y f:rename_formula f (ready P n D d X e Y)=ready (rename_parameters f P) (rename_term f n) (rename_term f D)
 (rename_term f d) (rename_term f X) (rename_term f e) (rename_term f Y).
Proof. unfold ready,middle,shifted;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!ArithmeticCheckerFacts.fact_rename,!ArithmeticOffsetLookupSyntax.mapped_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition scoped G P n X i a (H:derives G (ArithmeticTypingOffsetSetup.conditions P)) (C:derives G (ctx P n X)) (T:derives G (get P X i a)):derives G (sc P n a).
Proof. eapply ArithmeticLookupScope.scope_lookup;[exact (ArithmeticTypingOffsetModels.scope_input_capacity _ _ H)|exact (ArithmeticTypingOffsetModels.scope_original _ _ H)|
 exact (U.source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ H))|exact C|exact T]. Defined.
Definition via G P n D d X e Y i a j b z (H:derives G (ready P n D d X e Y)) (T:derives G (get P D i a)) (I:derives G (ArithmeticIndexOffset.offset Zero (Add d e) i j))
 (B:derives G (out P (Add d e) a b)) (Z:derives G (out P d a z)):derives G (endget P Y j b).
Proof.
 assert (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (field H). assert (bd:derives G (Le (Add d e) (src P))) by (field H).
 assert (db:derives G (Le d (src P))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact bd]).
 assert (eb:derives G (Le e (src P))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact bd]).
 assert (id:derives G (ArithmeticIndexOffset.offset Zero d i (Add i d))) by (apply or_right,and_intro;[apply zero|apply eq_reflexivity]).
 pose proof (ArithmeticOffsetLookupSyntax.use_map _ (sub P) (scope P) (table P) (scope P) (table P) D X Zero d i a (Add i d) z ltac:(field H) db T id Z) as mid.
 assert (go:derives G (O.start (sub P) n (Add n d) d a z)) by (apply and_intro;[exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|apply and_intro;[eapply scoped;[exact M|field H|exact T]|apply and_intro;[eapply scoped;[exact M|field H|exact mid]|exact Z]]]).
 pose proof (O.recover _ _ _ _ _ _ _ _ _ go bd B) as tail.
 assert (ij:derives G (ArithmeticIndexOffset.offset Zero e (Add i d) j)).
 { apply or_right,and_intro;[apply zero|eapply ArithmeticEquality.transitivity;[exact (ArithmeticIndexOffset.above_value G Zero (Add d e) i j (zero _ _) I)|apply symmetry,ArithmeticAdditionAssociativity.associative]]. }
 exact (ArithmeticOffsetLookupSyntax.use_map _ (sub P) (scope P) (table P) (out_bound P) (out_original P) X Y Zero e (Add i d) z j b ltac:(field H) eb mid ij tail).
Defined.
Definition point G P n D d X e Y i a j b (H:derives G (ready P n D d X e Y)) (T:derives G (get P D i a)) (I:derives G (ArithmeticIndexOffset.offset Zero (Add d e) i j))
 (B:derives G (out P (Add d e) a b)):derives G (endget P Y j b).
Proof. assert (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (field H).
 pose proof (renaming _ _ Datatypes.S H) as HH;rewrite ready_ren in HH. pose proof (renaming _ _ Datatypes.S T) as TT;rewrite ArithmeticCheckerFacts.fact_rename in TT.
 pose proof (renaming _ _ Datatypes.S I) as II;rewrite ArithmeticIndexOffset.offset_rename in II. pose proof (renaming _ _ Datatypes.S B) as BB;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in BB.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ (sub P) n Zero d a (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)
 (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ d e) ltac:(field H)) (zero _ _) (scoped _ P n D i a M ltac:(field H) T))|].
 unfold shift_formula;rewrite ArithmeticCheckerFacts.fact_rename;eapply (via _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term d)
 (shift_term X) (shift_term e) (shift_term Y) (shift_term i) (shift_term a) (shift_term j) (shift_term b) (Var 0));[apply under;exact HH|apply under;exact TT|apply under;exact II|apply under;exact BB|eapply and_right;apply here]. Defined.
Definition mapped G P n D d X e Y (H:derives G (ready P n D d X e Y)):derives G (shifted P D Y (Add d e)).
Proof.
 pose (b:=ArithmeticOffsetLookupSyntax.bound (sub P) (scope P));pose proof (push 4 b G _ H) as HH;unfold raise in HH;rewrite ready_ren in HH.
 apply introduce,imp_intro,imp_intro,imp_intro;eapply (point _ (up_parameters 4 P) (up 4 n) (up 4 D) (up 4 d) (up 4 X) (up 4 e) (up 4 Y) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under;exact HH|apply under,under,here|apply under,here|apply here]. Defined.
Definition join G P n D d X e Y (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) (C:derives G (ctx P n D)) (CX:derives G (ctx P (Add n d) X))
 (B:derives G (Le (Add d e) (src P))) (DX:derives G (middle P D X d)) (SF:derives G (state P (Add n d) X e Y)):derives G (state P n D (Add d e) Y).
Proof.
 assert (r:derives G (ready P n D d X e Y)) by (unfold ready;repeat first [exact M|exact C|exact CX|exact B|exact DX|field SF|apply and_intro]).
 pose proof (ArithmeticAdditionAssociativity.associative G n d e) as eq.
 unfold state;apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ SF)];split;[exact eq|split;[apply eq_reflexivity|exact tt]]|apply and_intro;[field SF|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact SF];split;[exact eq|split;[apply eq_reflexivity|exact tt]].
 - exact (mapped _ _ _ _ _ _ _ _ r).
Defined.
End ArithmeticFusedFuturePrefixComposition.
Print Assumptions ArithmeticFusedFuturePrefixComposition.join.
