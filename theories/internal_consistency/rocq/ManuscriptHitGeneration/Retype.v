(** Install the symmetric projected domain conversion and retain the forward
    codomain equation in the same receiving six-rule table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptFiringDomain Require Operand.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptProjectionCost Require Packet.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptHitGeneration Require Tables Family.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation sz:=Tables.stage.
Local Abbreviation width:=Tables.width.
Local Abbreviation P:=CertificateLabels.paired.
Local Abbreviation le G a b:=(derives G(Le a b)).
Theorem converted G e p n D E c s h C A i aa cc t (M:Tables.bank G e p)
 (arg:derives G(P(e 4)(e 5)(e 0)(e 1)n D E c s h C i))
 (dom:derives G(erases(sz e)(p 1)n A aa))(caller:derives G(erases(sz e)(p 1)n C cc))
 (edge:derives G(Sites.signed(sz e)(p 1)n t aa cc)):
 derives G(Operand.held(width e)(p 2)(p 3)n D E s h A i).
Proof.
 pose(a:=fun j=>nth j[n;D;E;c;s;h;C;A;i;t]Zero).
 pose(ty:=and_left _ _ _ arg);pose(mk:=and_right _ _ _ arg).
 pose(vs:=transitive _ _ _ _ (fst(fst(Tables.prices G e)))(Tables.to_stage G e)).
 pose(ls:=transitive _ _ _ _ (snd(Tables.prices G e))(Tables.to_stage G e)).
 assert(sm:Workspace.small G a(sz e)).
 { intros [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]];
   first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 ty)vs)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 ty)vs)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 ty)vs)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 ty)vs)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 ty)vs)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 mk)ls)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 5 ty)vs)
   |exact(Workspace.field _ _ _ _ _ 1 dom)
   |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 6 ty)vs)
   |exact(Workspace.field _ _ _ _ _ 1 edge)|destruct j;apply zero]. }
 pose(reg:=fun j=>nth j[n;t;aa;cc]Zero).
 assert(fields:Workspace.small G reg(sz e)).
 { intros [|[|[|[|j]]]];first[exact(sm 0)|exact(sm 9)|exact(Workspace.field _ _ _ _ _ 2 dom)|
  exact(Workspace.field _ _ _ _ _ 2 caller)|destruct j;apply zero]. }
 pose(copy:=Tables.staged G e p _ _ M edge).
 pose(sym:=fst(EquationStorage.store G(width e)(p 0)(Succ(Tables.raw_width e))(p 2)(sz e)EquationProgram.sym reg(Tables.six M)fields
   (reflexive _ _)(and_intro _ _ _ copy(eq_reflexivity _ _))(eq_reflexivity _ _))).
 apply(Operand.put _ _ _ _ _ _ _ (Operand.key a)).
 exact(CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Tables.six M)(Tables.labels M)(reflexive _ _)
  (Tables.paired _ _ _ _ _ _ _ _ _ _ _ M arg)(Tables.staged _ _ _ _ _ M caller)(Tables.staged _ _ _ _ _ M dom)sym
  (Operand.price G Operand.typing a(sz e)sm)(Operand.price G Operand.marks a(sz e)sm)).
Qed.

Lemma domain_path G e p n D E c s h C A i aa cc z(M:Tables.bank G e p)
 (arg:derives G(P(e 4)(e 5)(e 0)(e 1)n D E c s h C i))
 (dom:derives G(erases(sz e)(p 1)n A aa))(caller:derives G(erases(sz e)(p 1)n C cc))
 (path:derives G(Sites.answer(sz e)(p 1)z n aa cc)):derives G(Operand.held(width e)(p 2)(p 3)n D E s h A i).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ path);intros J f t m small edge.
 rewrite Operand.held_ren,Tables.width_ren.
 pose proof(m _ arg)as a;rewrite TypedCap.paired_ren in a.
 pose proof(m _ dom)as b;pose proof(m _ caller)as d;rewrite erases_ren,Tables.stage_ren in b,d;rewrite Tables.stage_ren in edge.
 exact(converted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Tables.move _ _ _ _ _ m M)a b d edge).
Qed.
Lemma family_path G e p n B D bb dd z (M:Tables.bank G e p)
 (body:derives G(erases(sz e)(p 1)(Succ n)B bb))(caller:derives G(erases(sz e)(p 1)(Succ n)D dd))
 (path:derives G(Sites.answer(sz e)(p 1)z(Succ n)bb dd)):derives G(Family.comparison(width e)(p 2)n B D).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ path);intros J f t m small edge;rewrite Family.comparison_ren,Tables.width_ren.
 pose proof(m _ body)as b;pose proof(m _ caller)as d;rewrite erases_ren,Tables.stage_ren in b,d;rewrite Tables.stage_ren in edge.
 pose(cp:=Tables.staged J(act f e)(act f p));pose(mm:=Tables.move _ _ _ _ _ m M).
 eapply Family.put;[exact(cp _ _ mm b)|exact(cp _ _ mm d)|exact(cp _ _ mm edge)].
Qed.
Lemma read_fields G V H z n A B C D Z (known:derives G(Packet.fields V H V H z n A B C D))
 (use:forall J f,moves G J f->forall aa bb cc dd,
 derives J(Packet.rows(rn f V)(rn f H)(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B)(rn f C)(rn f D)aa bb cc dd)->
 derives J(rename_formula f Z)):derives G Z.
Proof. unfold Packet.fields in known;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact known].
 match goal with |-derives (?F::?J) _=>exact(use _ _ (ArithmeticSourceModelWitnesses.under_block 4 G V F)
  (Var 3)(Var 2)(Var 1)(Var 0)(here J F))end.
Qed.
Definition joined U H K n D E s h A B D' i:=And(Operand.held U H K n D E s h A i)(Family.comparison U H n B D').
Lemma joined_ren U H K n D E s h A B D' i f:rename_formula f(joined U H K n D E s h A B D' i)=
 joined(rn f U)(rn f H)(rn f K)(rn f n)(rn f D)(rn f E)(rn f s)(rn f h)(rn f A)(rn f B)(rn f D')(rn f i).
Proof. unfold joined;cbn [rename_formula];rewrite Operand.held_ren,Family.comparison_ren;reflexivity. Qed.
Theorem from_fields G e p z n D E c s h i A B C D' (M:Tables.bank G e p)
 (arg:derives G(P(e 4)(e 5)(e 0)(e 1)n D E c s h C i))
 (out:derives G(Packet.fields(sz e)(p 1)(sz e)(p 1)z n A B C D')):
 derives G(joined(width e)(p 2)(p 3)n D E s h A B D' i).
Proof.
 eapply(read_fields _ _ _ _ _ _ _ _ _ _ out);intros J f m aa bb cc dd rows.
 pose proof(m _ arg)as a;rewrite TypedCap.paired_ren in a;rewrite Tables.stage_ren in rows.
 rewrite joined_ren,Tables.width_ren;pose(mm:=Tables.move _ _ _ _ _ m M).
 pose(ra:=and_left _ _ _ rows);pose(r1:=and_right _ _ _ rows);pose(rc:=and_left _ _ _ r1);pose(r2:=and_right _ _ _ r1).
 pose(rb:=and_left _ _ _ r2);pose(r3:=and_right _ _ _ r2);pose(rd:=and_left _ _ _ r3);pose(r4:=and_right _ _ _ r3).
 apply and_intro.
 - exact(domain_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm a ra rc (and_left _ _ _ r4)).
 - exact(family_path _ _ _ _ _ _ _ _ _ mm rb rd (and_right _ _ _ r4)).
Qed.
Print Assumptions from_fields.
