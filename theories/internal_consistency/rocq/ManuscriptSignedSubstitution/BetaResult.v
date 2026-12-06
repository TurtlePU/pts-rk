(** Turn the local beta square into a paid leaf of the enclosing signed tree. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedSubstitution Require Export Write.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Theorem seal G e n d x y(F:derives G(setup e))(key:derives G(Le d(e 0)))
 (square:derives G(BEx(Workspace.price(e 6))(fact(sh(e 11))(Succ(sh(e 10)))Context[sh n;Var 0;sh x;sh y]))):
 derives G(answer e false n d x y).
Proof.
 eapply ex_elim;[exact square|];unfold shift_formula;rewrite answer_ren.
 match goal with |-derives (?A::?J) _=>pose(h:=here J A);pose(m:=ArithmeticSourceModelWitnesses.under_binder G A)end.
 pose proof(m _ F)as M;rewrite setup_ren in M.
 pose proof(and_left _ _ _ h)as fit.
 unfold shift_term,Workspace.price in fit;rewrite ArithmeticTermTowerBounds.iterate_rename in fit.
 pose(size:=transitive _ _ _ _ fit(get _ _ leaf_room M)).
 apply(Answer.put _ _ _ _ _ _ _ (Var 0)).
 - eapply transitive;[exact size|apply ArithmeticTermTowerBounds.increasing].
 - exact(and_right _ _ _ h).
 - exact(Write.leaf _ _ _ _ M(m _ key)size).
Qed.
Print Assumptions seal.
