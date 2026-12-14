(** Inversion of the certificate-label reader. Every reported child is a
    physical certificate slot. In particular conversions forward slot two. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticSourceModelWitnesses
 ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallCongruence.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassLabels Require Import CertificateLabels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation rn:=rename_term.
Definition inputs G V H k a:=forall i c h,nth_error(children k a)i=Some[c;h]->derives G(row V H c h).
Lemma rec_rows k: recursive(instruction k)=map(invoke Tree)(children k Var).
Proof. destruct k;reflexivity. Qed.
Lemma inspect G V H c h Z (M:derives G(CertificateLabels.model V H))(L:derives G(row V H c h))
 (use:forall k J f a,moves G J f->derives J(Eq(certificate k a)(rn f c))->derives J(Eq(marks k a)(rn f h))->
 inputs J(rn f V)(rn f H)k a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply run;[|eapply member_instance;[exact M|exact(and_left _ _ _ L)|exact(and_right _ _ _ L)]].
 assert(each:forall k,branch(instruction k)G V Zero Zero H(Succ V)(invoke Tree[c;h])Z).
 { intro k;unfold branch.
   pose(r:=instruction k). pose(n:=ArithmeticClauseFormula.local_count(body r)).
   pose(D:=here (ArithmeticBoundedQuantifierBlocks.context n V G)
    (ArithmeticRelativeHornActions.matrix r Zero Zero H (Succ V)(invoke Tree[c;h]))).
   apply(use k _ (fun i=>n+i) Var (ArithmeticSourceModelWitnesses.under_block n G V _)).
   - exact(ArithmeticRelativeHornArguments.argument _ r Zero Zero H(Succ V)Tree [certificate k Var;marks k Var][c;h]0 eq_refl D).
   - exact(ArithmeticRelativeHornArguments.argument _ r Zero Zero H(Succ V)Tree [certificate k Var;marks k Var][c;h]1 eq_refl D).
   - intros i p t E;eapply(ArithmeticRelativeHornArguments.recursive_premise _ r Zero Zero H(Succ V) _ i Tree [p;t]);[| |exact D].
     + unfold r;rewrite rec_rows,length_map;apply nth_error_Some;rewrite E;discriminate.
     + unfold r;rewrite rec_rows;eapply nth_error_nth;rewrite nth_error_map,E;reflexivity. }
 change(branches(map instruction SubjectTags.all)G V Zero Zero H(Succ V)(invoke Tree[c;h])Z).
 generalize SubjectTags.all;induction l;[exact tt|split;[apply each|exact IHl]].
Qed.
Lemma code_ren tag xs f:rn f(node tag xs)=node tag(map(rn f)xs).
Proof. unfold node;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma component G xs ys i (E:derives G(Eq(codes xs)(codes ys)))(L:length xs=length ys):
 derives G(Eq(nth i xs Zero)(nth i ys Zero)).
Proof.
 revert xs ys E L;induction i;intros [|a xs][|b ys]eq0 same;try discriminate;try apply eq_reflexivity.
 - exact(ArithmeticPairDeductions.first _ _ _ _ _ eq0).
 - apply IHi;[exact(ArithmeticPairDeductions.second _ _ _ _ _ eq0)|now inversion same].
Qed.
Theorem lambda G V H a b A s B p h Z (M:derives G(CertificateLabels.model V H))
 (L:derives G(row V H (node CAbstraction[a;b;A;s;B;p])h))
 (use:forall J f,moves G J f->forall t,derives J(row(rn f V)(rn f H)(rn f p)t)->
 derives J(Eq(lam(SubjectTags.grades(rn f a)(rn f b))t)(rn f h))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect _ _ _ _ _ _ M L);intros k J f v m C H0 rows;destruct k;rewrite code_ren in C.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
 pose proof(ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ C)as ls.
 apply(use _ _ m (v 6)).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [v 5;v 6]);[|exact(rows 0 _ _ eq_refl)].
   split;[exact(component _ _ _ 5 ls eq_refl)|split;[apply eq_reflexivity|exact tt]].
 - eapply transitivity;[|exact H0].
   apply ArithmeticBinaryConstructors.binary_equal;[apply ArithmeticBinaryConstructors.binary_equal|apply eq_reflexivity].
   + apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry];exact(component _ _ _ 0 ls eq_refl).
   + apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry];exact(component _ _ _ 1 ls eq_refl).
Qed.
Theorem conversion G V H A B p e h (M:derives G(CertificateLabels.model V H))
 (L:derives G(row V H (node CConversion[A;B;p;e])h)):derives G(row V H p h).
Proof.
 eapply(inspect _ _ _ _ _ _ M L);intros k J f v m C H0 rows;destruct k;rewrite code_ren in C.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
 pose proof(ArithmeticTreeDeductions.unary_injective _ CConversion _ _ C)as ls.
 unfold row;rewrite fact_rename;eapply(ArithmeticFactTransport.transport _ _ _ _ [v 2;v 4]);[|exact(rows 0 _ _ eq_refl)].
 split;[exact(component _ _ _ 2 ls eq_refl)|split;[exact H0|exact tt]].
Qed.
Print Assumptions inspect.
Print Assumptions lambda.
Print Assumptions conversion.
