(** Decode an actual labelled binder edge. Its certified source context
    prices both the old declaration and the next financial index. *)
From Stdlib Require Import List Lia.
From ManuscriptCutContext Require Price State.
From ManuscriptCutTip Require Step.
From ManuscriptCompactPrice Require Budget.
From ManuscriptFormationGraph Require CutSpine CutAppBase.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticFiniteComprehension ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticOffsetShiftProgram ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Definition allowance(mode:bool)(e:env):=if mode then Price.source(e 1) else e 19.
Definition bank mode(e:env) z:=And(model(e 5)(e 6)(Succ(e 5)))(And(Le(CutSpine.word e)(e 5))(Le(allowance mode e)z)).
Lemma bank_ren mode e z f:rename_formula f(bank mode e z)=bank mode(mapped(rn f)e)(rn f z).
Proof. unfold bank;cbn [rename_formula];rewrite model_rename;destruct mode;reflexivity. Qed.

Theorem extension G mode e z D E k u A Y(bank0:derives G(bank mode e z))(within:le G(ext D A)(e 1))
 (context:le G E(Budget.price z D))(donor:le G u(Budget.price(e 1)D))
 (image:derives G(CutSpine.act_term mode e k u A Y)):
 le G(ext E Y)(Budget.price z(ext D A)).
Proof.
 apply Price.extend;[exact context|].
 eapply transitive;[|exact(and_right _ _ _(and_right _ _ _ bank0))].
 destruct mode;[exact(Price.cut _ _ _ _ _ _ _ _ _ (and_left _ _ _ bank0)within donor image)|
 exact(Workspace.field _ _ _ _ _ 3 image)].
Qed.
Lemma decoded G mode e z T i x y v (bank0:derives G(bank mode e z))
 (old:derives G(State.state e z T i))(bound:le G y(CutSpine.word e))
 (dx:derives G(digit T(Succ(CutSpine.word e))i x))(dy:derives G(digit T(Succ(CutSpine.word e))(Succ i)y))
 (link:derives G(CutSpine.link mode e v i x y)):derives G(State.state e z T(Succ i)).
Proof.
 pose(data:=and_right _ _ _ link);cbn[ArithmeticClauseInvariant.formulas]in data.
 pose(xeq:=and_left _ _ _ data);pose(yeq:=and_left _ _ _(and_right _ _ _ data)).
 pose(prev:=State.read G e v z T i old(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ xeq dx)).
 pose(within:=CutAppBase.field G e(ManuscriptCutTip.Step.next v)1 ltac:(lia)).
 assert(cert:derives G(CutSpine.certified e(CutSpine.next v))).
 { eapply CutAppBase.shift_tip;[exact yeq|exact(and_left _ _ _ link)]. }
 pose(fit:=within cert).
 apply(State.put G e(ManuscriptCutTip.Step.next v)z T(Succ i)).
 - exact(transitive _ _ _ _ (left_equality _ _ _ _ yeq bound)(and_left _ _ _(and_right _ _ _ bank0))).
 - exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ yeq dy).
 - apply and_intro.
   + eapply(extension G mode e z(v 1)(v 3)i(v 4)(v 10)(v 11)bank0 fit(and_left _ _ _ prev)(and_right _ _ _ prev));pull data.
   + destruct mode.
     * eapply Price.raise;[exact(and_left _ _ _ bank0)|exact(and_right _ _ _ prev)|pull data].
     * eapply left_equality;[pull data|]. eapply transitive;[exact(and_right _ _ _ prev)|].
       apply Price.mono,ArithmeticCallBounds.forget_successor,Price.left.
Qed.
Lemma edge G mode e z T i x y (bank0:derives G(bank mode e z))(old:derives G(State.state e z T i))
 (ends:derives G(ManuscriptCutTip.Step.digits e T i x y))(link:derives G(CutSpine.edge mode e i x y)):
 derives G(State.state e z T(Succ i)).
Proof.
 eapply(RoundLogic.eliminate G 12 _ (CutSpine.template mode)[i;x;y]e _ link).
 intros J f m v fits data;cbn[map] in data;rewrite CutSpine.link_at in data;rewrite State.state_ren.
 pose proof(m _ bank0)as b;rewrite bank_ren in b.
 pose proof(m _ old)as prev;rewrite State.state_ren in prev.
 pose proof(m _ ends)as d;rewrite ManuscriptCutTip.Step.digits_ren in d.
 exact(decoded _ _ _ _ _ _ _ _ _ b prev(and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))(and_right _ _ _(and_right _ _ _ d))data).
Qed.
Theorem line G mode e z T i (bank0:derives G(bank mode e z))(old:derives G(State.state e z T i))
 (line:derives G(RoundPath.line(CutSpine.edge_code mode)T(CutSpine.word e)i e)):
 derives G(State.state e z T(Succ i)).
Proof.
 eapply(RoundPath.read_line _ _ _ _ _ _ _ line);intros J f m x y xb yb d;rewrite State.state_ren.
 pose proof(m _ bank0)as b;rewrite bank_ren in b.
 pose proof(m _ old)as prev;rewrite State.state_ren in prev.
 pose proof(and_right _ _ _(and_right _ _ _ d))as action;rewrite CutSpine.edge_at in action.
 exact(edge _ _ _ _ _ _ _ _ b prev(and_intro _ _ _ yb(and_intro _ _ _ (and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))))action).
Qed.
Print Assumptions line.
