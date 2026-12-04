(** The lifted operator ends at the redex whose operand is still old.
    One transitivity connects it to the lifted operand. Both beta rows
    and that transitivity are charged together on the final physical key. *)
From ManuscriptPricedJoin Require Join Key Pair.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptUntaggedEquality Require Sites.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation red := (SignedRows.redex TypingProgram.dummy).
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation sc W R n a := (fact R (Succ W) Scope [n;a]).
Local Abbreviation sub W R u b x := (fact R (Succ W) Substitute [Zero;u;b;x]).

Lemma red_key G h b u (sb:le G b(Q h))(su:le G u(Q h)) : le G(red b u)(Key.cap 13 h).
Proof.
 apply(Key.paid (Key.red (Key.field 0)(Key.field 1)) G (SignedRows.regs[b;u]) h).
 intros [|[|i]];cbn [SignedRows.regs nth];try assumption;destruct i;apply zero.
Qed.
Definition combined := Key.both (Key.field 0)(Key.field 1)(Key.field 2)(Key.field 3)
 (Key.join (Key.field 4)(Key.field 5)).
Lemma combined_key G h s u t v p q
 (bs:le G s(Q h))(bu:le G u(Q h))(bt:le G t(Q h))(bv:le G v(Q h))
 (bp:le G p(Q h))(bq:le G q(Q h)):
 le G (BetaJoin.both_code s u t v (binary ETrans p q)) (Key.cap 21 h).
Proof.
 apply(Key.paid combined G (SignedRows.regs[s;u;t;v;p;q]) h).
 intros [|[|[|[|[|[|i]]]]]];cbn [SignedRows.regs nth];try assumption;destruct i;apply zero.
Qed.

Theorem rows G V H W R n s u x t v y p q B h
 (six:derives G(TypingProgram.model V R(Succ W)H))(space:le G(BetaJoin.limit B)V)
 (w:le G W B)(ticket:le G(Key.cap 21 h)B)
 (ann:derives G(sc W R n TypingProgram.dummy))(ls:derives G(sc W R(Succ n)s))
 (lu:derives G(sc W R n u))(rs:derives G(sc W R(Succ n)t))(rv:derives G(sc W R n v))
 (lc:derives G(sub W R u s x))(rc:derives G(sub W R v t y))
 (left:derives G(SignedRows.row V H n p(red s u)(red t u)))
 (right:derives G(SignedRows.row V H n q(red t u)(red t v)))
 (bs:le G s(Q h))(bu:le G u(Q h))(bt:le G t(Q h))(bv:le G v(Q h))
 (bp:le G p(Q h))(bq:le G q(Q h)) : derives G(Sites.answer V H (Key.cap 21 h) n x y).
Proof.
 pose(fits:=fun k (kfit:k<=21)=>transitive _ _ _ _ (Pair.grow k 21 G h kfit)ticket).
 pose(red_fit:=fun b a bw aw=>transitive _ _ _ _ (red_key G h b a bw aw)(fits 13 ltac:(lia))).
 pose(ns:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 lu)w).
 pose(args:=SignedRows.regs[n;p;q;red s u;red t u;red t v]).
 assert(slots:Workspace.small G args B).
 { intros [|[|[|[|[|[|i]]]]]];cbn [args SignedRows.regs nth];
   first[exact ns|exact(transitive _ _ _ _ bp (fits 0 ltac:(lia)))|
   exact(transitive _ _ _ _ bq (fits 0 ltac:(lia)))|apply red_fit;assumption|destruct i;apply zero]. }
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 640 ltac:(lia) G B)space).
 pose(mid:=fst(EquationStorage.store G V R (Succ W) H B trans args six slots fee
  (and_intro _ _ _ left (and_intro _ _ _ right (eq_reflexivity _ _))) (eq_reflexivity _ _))).
 apply(Sites.put _ _ _ _ _ _ _ _ (combined_key _ _ _ _ _ _ _ _ bs bu bt bv bp bq)).
 eapply Join.install;[exact six|exact space|exact w| |exact ann|exact ls|exact lu|exact rs|exact rv|exact lc|exact rc|exact mid].
 exact(transitive _ _ _ _ (Join.trans_key _ _ _ _ bp bq)(fits 5 ltac:(lia))).
Qed.
Print Assumptions rows.
