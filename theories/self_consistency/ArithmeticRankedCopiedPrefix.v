(** Instantiate the product comparison at the actual length and selected
    index of any available typed prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticWorkerBodyLabelledLambda ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix ArithmeticRankedCopiedFunction ArithmeticRankedLookupInterfaces ArithmeticSelectedDeclarationTransport ArithmeticOffsetContextData ArithmeticSourceModelWitnesses.
Module ArithmeticRankedCopiedPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation fs:=(nat->term).
Local Abbreviation model:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation name:=(unary TVar).
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation seed F:=(ArithmeticOffsetContextData.seed (O.contexts F)).
Definition args n D d E i c U V A B a x b y asort u bsort v h (j:nat):=
 match j with 0=>n|1=>D|2=>Zero|3=>E|4=>i|5=>Add i d|6=>c|7=>U|8=>V|9=>A|10=>B|11=>a|12=>x|13=>b|14=>y|15=>asort|16=>u|17=>bsort|18=>v|_=>h end.
Theorem matches G F Y n D d E i c U V A B a x b y asort u bsort v h (M:derives G (cond F))
 (Y0:derives G (model Y)) (BD:derives G (Le d (O.amount F))) (BE:derives G (Le E (seed F)))
 (PR:derives G (ArithmeticTypedOffsetPrefix.state F n D d E)) (L:derives G (lookup (src F) D i (Pi U V)))
 (T:derives G (typing (src F) n D (Pi U V) (Sort h))) (O0:derives G (grades (src F) n D U V a x b y))
 (F0:derives G (typing Y (Add n d) E (name c) (Pi A B))) (N:derives G (number Y c (Add i d)))
 (R:derives G (grades Y (Add n d) E A B asort u bsort v)):derives G (And (Eq u x) (Eq v y)).
Proof.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G F d M BD)|].
 match goal with |-derives (?J::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G J) end.
 pose (F':=ArithmeticTypingOffsetReamount.at_amount (O.rename_parameters S F) (shift_term d) (Var 0)).
 pose (Y':=ArithmeticHereditaryNormalSetup.rename_parameters S Y).
 pose (p:=args (shift_term n) (shift_term D) (shift_term d) (shift_term E) (shift_term i) (shift_term c) (shift_term U) (shift_term V) (shift_term A) (shift_term B) (shift_term a) (shift_term x) (shift_term b) (shift_term y) (shift_term asort) (shift_term u) (shift_term bsort) (shift_term v) (shift_term h)).
 assert (mm:derives _ (cond F')) by (eapply and_right;apply here).
 pose proof (m _ T) as tt;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in tt.
 pose proof (m _ PR) as pr;rewrite ArithmeticTypedOffsetPrefix.state_rename in pr.
 apply (ArithmeticRankedCopiedFunction.matches _ F' Y' p);constructor;first [exact mm|pose proof (m _ Y0) as yy;rewrite ArithmeticTypedSourceTransfer.models_rename in yy;exact yy|
 eapply (ArithmeticTypedOffsetPrefix.realize _ F');[exact mm|eapply (ArithmeticTypingOffsetCarrier.typed_context _ F');[exact mm|exact tt]|exact pr|exact (m _ BE)]|
 unfold lookup in L|-*;pose proof (m _ L) as ll;rewrite fact_rename in ll;cbn [map] in ll;rewrite ArithmeticBinaryConstructors.binary_rename in ll;exact ll|
 exact tt|pose proof (m _ O0) as oo;rewrite ArithmeticRankedLookupInterfaces.grades_ren in oo;exact oo|apply or_right,and_intro;[apply zero|apply eq_reflexivity]|
 pose proof (m _ F0) as ff;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in ff;exact ff|
 pose proof (m _ N) as nn;rewrite number_rename in nn;exact nn|pose proof (m _ R) as rr;rewrite ArithmeticRankedLookupInterfaces.grades_ren in rr;exact rr].
Qed.
End ArithmeticRankedCopiedPrefix.
Print Assumptions ArithmeticRankedCopiedPrefix.matches.
