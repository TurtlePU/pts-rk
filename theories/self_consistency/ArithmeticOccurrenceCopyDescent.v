(** Descending a substitution into an application retains one replacement
    and cutoff for both source occurrences. The actual child decorations
    come from the same copy that produced the parent decoration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticStampCopyProgram ArithmeticStampCopyViews ArithmeticRankedRedexProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceCopyDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Definition models (p:fs):=And (ArithmeticCheckerFacts.model (p 0)(p 1)(Succ(p 0)))(ArithmeticStampCopyProgram.model (p 2)(p 1)(Succ(p 0))(p 3)).
Definition subterm (p:fs) k x t u:=raw (p 1)(Succ(p 0)) Substitute [k;x;t;u].
Definition sublabel (p:fs) k z t l a:=cp (p 3)(p 2) z k t l a.
Definition move p k x z t l u a:=And (subterm p k x t u)(sublabel p k z t l a).
Lemma models_ren p f:rename_formula f (models p)=models (ren f p).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticStampCopyProgram.model_rename;reflexivity. Qed.
Lemma move_ren p k x z t l u a f:rename_formula f (move p k x z t l u a)=move (ren f p)(rn f k)(rn f x)(rn f z)(rn f t)(rn f l)(rn f u)(rn f a).
Proof. unfold move,subterm,sublabel;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticStampCopyProgram.copied_rename;reflexivity. Qed.
Definition raw_children G p k x f a y w (M:derives G (models p))(O:derives G (subterm p k x (app f a)(app y w))):derives G (And (subterm p k x f y)(subterm p k x a w)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G AppNode (p 0)(p 1) k x f a (app y w)(and_left _ _ _ M) O)].
 unfold raise,subterm;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.fact_rename;match goal with |-derives (?H::?J) _=>pose proof (here J H) as d end.
 pose proof (and_left _ _ _ d) as E;unfold up in E;rewrite binary_rename in E;pose proof (and_left _ _ _ (and_right _ _ _ d)) as arg.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact d]|eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact d]].
 all: repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;first [exact arg|eapply binary_first;exact E|eapply binary_second;exact E]].
Defined.
Definition stamp_children G p k z f a g l r v b c (M:derives G (models p))(O:derives G (sublabel p k z (app f a)(mark g l r)(mark v b c))):derives G (And (Eq g v)(And (sublabel p k z f l b)(sublabel p k z a r c))).
Proof.
 eapply (ArithmeticStampCopyViews.application G (p 2)(p 3)(p 0)(p 1) z k f a l r g (mark v b c));[eapply and_right;exact M|exact O|].
 intros J h b0 c0 m E L R;unfold mark in E;rewrite !ArithmeticCallSyntax.pair_rename in E;unfold sublabel;cbn [rename_formula];rewrite !ArithmeticStampCopyProgram.copied_rename.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ E) as F.
 apply and_intro;[apply symmetry;eapply ArithmeticPairDeductions.first;exact E|apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact L]|eapply ArithmeticFactTransport.transport;[|exact R]]].
 all: repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;first [eapply ArithmeticPairDeductions.first;exact F|eapply ArithmeticPairDeductions.second;exact F]].
Defined.
Theorem application G p k x z f a l r g y w b c v (M:derives G (models p))(O:derives G (move p k x z (app f a)(mark g l r)(app y w)(mark v b c))):
 derives G (And (Eq g v)(And (move p k x z f l y b)(move p k x z a r w c))).
Proof. pose proof (raw_children _ _ _ _ _ _ _ _ M (and_left _ _ _ O)) as R;pose proof (stamp_children _ _ _ _ _ _ _ _ _ _ _ _ M (and_right _ _ _ O)) as S;apply and_intro;[eapply and_left;exact S|apply and_intro;apply and_intro;first [eapply and_left;exact R|eapply and_right;exact R|eapply and_left;eapply and_right;exact S|do 2 eapply and_right;exact S]]. Qed.
End ArithmeticOccurrenceCopyDescent.
Print Assumptions ArithmeticOccurrenceCopyDescent.application.
