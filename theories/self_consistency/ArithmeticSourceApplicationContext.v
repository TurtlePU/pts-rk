(** Keep the literal rule's original Context and grade reserve available
    after opening the observation window and selecting a normalized depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticNaturalFunctionality ArithmeticFactTransport
 ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticSourcePremiseInduction.
Module ArithmeticSourceApplicationContext.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation rn:=rename_term.
Definition at_depth (e:fs) z C n:=And (fact (e 1)(Succ(e 0)) Natural [z;n]) (fact (e 1)(Succ(e 0)) Context [n;C]).
Lemma depth_ren e z C n f:rename_formula f (at_depth e z C n)=at_depth (act f e)(rn f z)(rn f C)(rn f n).
Proof. unfold at_depth;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma depth_sub e z C n f:subst_formula f (at_depth e z C n)=at_depth (fun i=>subst_term f (e i))(subst_term f z)(subst_term f C)(subst_term f n).
Proof. unfold at_depth;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Definition guard rich (e:fs) c z C:=if rich:bool then And (Le (ArithmeticTermTowerBounds.iterate 177 c)(e 0))
 (BEx (e 0) (at_depth (act S e)(shift_term z)(shift_term C)(Var 0))) else Eq Zero Zero.
Lemma guard_ren rich e c z C f:rename_formula f (guard rich e c z C)=guard rich (act f e)(rn f c)(rn f z)(rn f C).
Proof. destruct rich;[|reflexivity];unfold guard,BEx;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename,depth_ren;unfold at_depth,act,shift_term;cbn [rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition build G rich (e:fs) c z C n (cap:derives G (Le (ArithmeticTermTowerBounds.iterate 177 c)(e 0))) (N:derives G (fact (e 1)(Succ(e 0)) Natural [z;n]))
 (H:derives G (fact (e 1)(Succ(e 0)) Context [n;C])):derives G (guard rich e c z C).
Proof. destruct rich;[|apply eq_reflexivity];apply and_intro;[exact cap|].
 apply (ex_intro _ _ n);unfold inst;cbn [subst_formula];rewrite depth_sub;unfold at_depth,act;cbn [subst_term];rewrite !instantiate_shift_term.
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ _ 1 N)|apply and_intro;assumption].
Defined.
Definition sample G (e:fs) c z C n (M:derives G (model (e 0)(e 1)(Succ(e 0)))) (H:derives G (guard true e c z C)) (N:derives G (fact (e 1)(Succ(e 0)) Natural [z;n])):
 derives G (fact (e 1)(Succ(e 0)) Context [n;C]).
Proof.
 eapply ex_elim;[eapply and_right;exact H|];unfold shift_formula;rewrite fact_rename.
 pose proof (renaming _ _ S M) as mm;rewrite model_rename in mm;pose proof (renaming _ _ S N) as nn;rewrite fact_rename in nn.
 match goal with |-derives (?X::?K) _=>pose proof (and_right _ _ _ (here K X)) as pair end.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;exact pair];split;[|split;[apply eq_reflexivity|exact tt]].
 eapply ArithmeticNaturalFunctionality.natural_unique;[apply under;exact mm|eapply and_left;exact pair|apply under;exact nn].
Defined.
End ArithmeticSourceApplicationContext.
Print Assumptions ArithmeticSourceApplicationContext.sample.
