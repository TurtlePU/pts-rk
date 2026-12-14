(** Bounded induction on the original six-rule typing certificate. Each child
    is queried at the mark returned by its parent's certificate-label row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticProjectedRawInput ArithmeticFactTransport ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptOperandWalk Require Formation.
From ManuscriptDeletionWalk Require ApplicationScope.
From ManuscriptReachRaw Require Import MarkLogic Marks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Local Ltac send_call m I j name:=pose proof(I j _ eq_refl)as name;rewrite point in name;
 let T:=fresh in pose proof(m _ name)as T;rewrite action_ren in T;clear name;rename T into name.
Local Ltac send_num m F old j name:=pose proof(m _ (Marks.number _ _ _ _ F (old j _ _ eq_refl)))as name;rewrite fact_rename in name.

Lemma cases:TypingInduction.handles schema(setup Var).
Proof.
 intros G p a x op member six pool parent locals fields kids old I.
 rewrite setup_sub in pool.
 assert(vb:derives G(Le(p 0)(p 8)))by(part pool).
 pose(nfit:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 parent)vb).
 pose(sfit:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 parent)vb).
 assert(src:derives G(model(p 3)(p 2)(Succ(p 3))))by(part pool).
 pose(middle:=Marks.raw _ _ pool).
 pose(full:=ApplicationScope.recover G false(p 0)(p 1)(p 3)(p 2)(p 6)(p 7)(p 8)
  (x 1)(x 2)(x 3)(x 0)(x 4)(x 5)(x 6)src six parent middle
  (transitive _ _ _ _ (ArithmeticProjectedRawInput.low_cost G(p 8)) ltac:(part pool)) nfit sfit).
 rewrite point;eapply adjust;[exact(fields 0)|exact(fields 3)|].
 destruct op;cbn in member;try solve[exfalso;intuition discriminate].
 all: apply put;intros J f m h lab;pose proof(m _ pool)as M;rewrite setup_ren in M;
   cbn [head_row typing snd nth] in lab |- *;rewrite LabelViews.code_ren in lab.
 all: pose(nn:=m _ (transitive _ _ _ _ (locals 0 ltac:(cbn;lia)) vb)).
 - exact(Marks.frozen J false(act f p)(act f a)_ h M nn lab).
 - pose(sc:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _(fields 0))(symmetry _ _ _(fields 4))full).
   pose proof(m _ sc)as varsc;rewrite fact_rename in varsc;cbn [head_row typing snd nth map]in varsc;
   unfold var in varsc;rewrite ArithmeticArgumentPruning.unary_rename in varsc.
   exact(Marks.variable _ _ _ _ _ M lab varsc).
 - exact(Marks.frozen J true(act f p)(act f a)_ h M nn lab).
 - send_call m I 0 body. send_num m pool old 0 na. send_num m pool old 1 nb.
   exact(Marks.abstraction _ _ _ _ _ _ _ _ _ _ _ _ M nn lab na nb body).
 - send_call m I 0 fn. send_call m I 1 arg.
   exact(Marks.application J(act f p)_ (act f a)h M nn lab fn arg).
 - send_call m I 0 child.
   exact(get _ _ _ _ _ child(LabelViews.conversion _ _ _ _ _ _ _ _ (Marks.labels _ _ M)lab)).
Qed.

Theorem from_pair G p n D E c s h T g (six:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (pool:derives G(setup p))(P:derives G(CertificateLabels.paired(p 4)(p 5)(p 0)(p 1)n D E c s h T g)):
 derives G(scoped(p 6)(p 7)n h).
Proof.
 pose(x:=fun i=>nth i[c;n;D;E;s;T;g]Zero).
 pose proof(TypingInduction.over_typing schema(setup Var)small cases G p x six ltac:(rewrite setup_sub;exact pool)(and_left _ _ _ P))as result.
 rewrite point in result;exact(get _ _ _ _ _ result(and_right _ _ _ P)).
Qed.
Print Assumptions from_pair.
