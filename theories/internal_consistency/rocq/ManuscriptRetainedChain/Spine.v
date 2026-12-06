(** Each native layer contributes five arbitrary EA terms. The final
    slot names the tail of the physical sort, variable or product key. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptPricedOneConversion Require Lambda.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition rest (s:env)i:=s(5+i).
Fixpoint code (layers:nat) (kind:Leaves.kind)(s:env):term:=
 match layers with
 | O=>unary(Leaves.tag kind)(s 0)
 | S n=>Lambda.key(s 0)(s 1)(s 2)(s 3)(s 4)(code n kind(rest s))
 end.
Lemma code_ren layers kind s f:rn f(code layers kind s)=code layers kind(act f s).
Proof.
 revert s;induction layers as [|n ih];intros s;cbn [code].
 - apply ArithmeticArgumentPruning.unary_rename.
 - rewrite Lambda.key_ren,ih;reflexivity.
Qed.
Print Assumptions code_ren.
