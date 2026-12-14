(** A standalone beta request whose three substitution rows all come from
    the source raw oracle. Their physical output fields pay the three prices. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachRoot Require Import Layout Test.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition old_operand (p a:env):=typed(p 0)(p 1)(a 0)(a 1)(a 2)(a 10)(a 11)(a 3)(a 4).
Definition raw_cut (p:env) u b s:=fact(p 2)(Succ(p 3))Substitute[Zero;u;b;s].
Theorem from_compact G p next a (tables:Prepared.bank G p next)
 (window:le G(p 20)(p 21))(body:derives G(Layout.body p a))
 (old:derives G(old_operand p a))(operand:derives G(Layout.operand p a))
 (subject:derives G(raw_cut p(a 11)(a 6)(a 13)))
 (marks:derives G(raw_cut p(a 12)(a 7)(a 14)))
 (family:derives G(raw_cut p(a 11)(a 8)(a 15))):Test.checked G p a.
Proof.
 pose(fee:=Prepared.fees _ _ _ tables).
 pose(src:=and_left _ _ _ fee).
 pose(raw:=and_left _ _ _(and_right _ _ _ fee)).
 pose(b:=raw_banks _ p (Prepared.fixed _ _ _ tables)).
 pose(copy:=LookupBanks.copy _ _ b 0 10 ltac:(cbn;auto)ltac:(cbn;tauto)
   (transitive _ _ _ _ (sz _ _ b)(zw _ _ b))).
 pose(width:=and_left _ _ _(and_right _ _ _(Prepared.widths _ _ _ tables))).
 assert(out:le G(p 3)(p 20)).
 { eapply transitive;[exact raw|]. eapply right_equality;[apply symmetry;exact width|
   apply (ArithmeticTermTowerBounds.increasing 1088)]. }
 eapply Test.from_rows;[exact tables|exact body|exact operand| |exact window| | | | |].
 - exact(and_intro _ _ _ (copy _ _ subject)(and_intro _ _ _(copy _ _ marks)(copy _ _ family))).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 old)
   (transitive _ _ _ _ src(ArithmeticTermTowerBounds.increasing 108 G(p 30)))).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 old)
   (transitive _ _ _ _ src(ArithmeticTermTowerBounds.increasing 2 G(p 30)))).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 subject)out).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 marks)out).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 family)out).
Qed.
Print Assumptions from_compact.
