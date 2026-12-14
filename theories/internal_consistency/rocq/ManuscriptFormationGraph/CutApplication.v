(** Original rule 6 for an arbitrary dependent codomain. The ordinary
    operator-regularity IH and the primitive cut adapters are the only proof
    services; the operand, family and result witnesses come from actual rows. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require AppView Application ProductRows MeasuredRow CutFrames CutCodomain CutCollect.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ap:=(binary TApp).
Definition packed Q S V H d D y cap g:=MeasuredRow.pack Q S V H(tj d D y(U g))cap.
Definition pattern:=packed(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 0).
Definition result W Q S V H d D y cap:=RoundLogic.locals 1 W pattern[Q;S;V;H;d;D;y;cap](fun _=>Zero).
Lemma result_ren W Q S V H d D y cap f:rename_formula f(result W Q S V H d D y cap)=
 result(rn f W)(rn f Q)(rn f S)(rn f V)(rn f H)(rn f d)(rn f D)(rn f y)(rn f cap).
Proof. unfold result;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma keep G W Q S V H d D y cap g s
 (grade:derives G(Le g W))(le:derives G(Le s cap))(P:derives G(packed Q S V H d D y s g)):
 derives G(result W Q S V H d D y cap).
Proof.
 pose(w:=fun _ : nat=>g).
 eapply(RoundLogic.introduce G 1 _ pattern _ _ w);[intros;exact grade|].
 unfold RoundLogic.call,pattern,packed,MeasuredRow.pack at 1;rewrite RoundLogic.locals_sub.
 change(derives G(MeasuredRow.pack Q S V H(tj d D y(U g))cap)).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ P);intros J f p k m row dep paid;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ p k row dep(transitive _ _ _ _ paid(m _ le))).
Qed.
Definition fixed W R V H Q S b cap U0 K:=CutCodomain.window W R V H Q S b cap Zero Zero Zero Zero Zero Zero Zero Zero U0 K.
Lemma fixed_resources W R V H Q S b cap U0 K f:
 rename_formula f(CutCollect.available(fixed W R V H Q S b cap U0 K))=
 CutCollect.available(fixed(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f cap)(rn f U0)(rn f K)).
Proof. rewrite CutCollect.available_ren;reflexivity. Qed.
Lemma fixed_reserve X W R V H Q S b cap U0 K f:
 rename_formula f(CutFrames.reserve X(fixed W R V H Q S b cap U0 K))=
 CutFrames.reserve X(fixed(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f cap)(rn f U0)(rn f K)).
Proof. unfold CutFrames.reserve;rewrite RoundLogic.call_ren;reflexivity. Qed.
Lemma digits G X W R V H Q S b U0 K d D A B u y g p q j r c
 (a:=fixed W R V H Q S b c U0 K)(sites:CutFrames.primitive X)
 (fund:derives G(CutCollect.available a))(room:derives G(CutFrames.reserve X a))
 (M:derives G(model W R(Succ W)))(width:derives G(Le W b))
 (offset:derives G(ArithmeticOffsetShiftProgram.model U0 S(Succ Q)K(Succ U0)))
 (root:derives G(Eq(pair_term j(pair_term r(codes[p;q])))c))
 (op:derives G(MeasuredRow.pack W R V H(tj d D(pi A B)(U g))p))
 (arg:derives G(rr W R Tree[q;tj d D u A]))(sub:derives G(rr W R Substitute[Zero;u;B;y])):
 derives G(result W Q S V H d D y c).
Proof.
 pose(dim:=and_left _ _ _(and_right _ _ _ fund)). pose(fees:=and_right _ _ _(and_right _ _ _ fund)).
 pose(WQ:=transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)(and_left _ _ _ fees))).
 pose(Dw:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ WQ)(and_left _ _ _(and_right _ _ _ fees))).
 eapply(Application.cut_input G W R W R V H d D A B g u p q j r c _ M M dim Dw root op arg).
 intros J f w h m forms dep _ _ fee;rewrite result_ren.
 unfold ProductRows.data in forms;cbn[ArithmeticClauseInvariant.formulas]in forms.
 pose(tail:=and_right _ _ _(and_right _ _ _(and_right _ _ _ forms))).
 pose(grade:=Workspace.field _ _ _ _ _ 0(and_left _ _ _ tail)).
 pose(family:=and_left _ _ _(and_right _ _ _(and_right _ _ _ tail))).
 pose proof(m _ M)as raw;rewrite model_rename in raw.
 pose proof(m _ offset)as offs;rewrite ArithmeticOffsetShiftProgram.model_rename in offs.
 pose proof(m _ fund)as F;unfold a in F;rewrite fixed_resources in F.
 pose proof(m _ room)as B0;unfold a in B0;rewrite fixed_reserve in B0.
 pose proof(m _ arg)as operand;rewrite fact_rename in operand;cbn[map]in operand;rewrite ArithmeticTypedSourceTreeViews.tj_rename in operand.
 pose proof(m _ sub)as cut;rewrite fact_rename in cut.
 pose(bound:=transitive _ _ _ _ (CutCodomain.fee J(rn f q)h)fee).
 pose(out:=CutFrames.cut J X(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
 (rn f q)(rn f d)(rn f D)(rn f A)(w 0)(rn f u)(rn f B)(w 3)(rn f U0)(rn f K)(w 7)h(rn f y)
 sites B0 raw F(m _ width)offs operand family dep cut bound).
 exact(keep _ _ _ _ _ _ _ _ _ _ _ _ grade bound out).
Qed.
Definition subject d D t u y:=tj d D(ap t u)y.
Definition code d D A B t u y cs:=pair_term(subject d D t u y)(pair_term(AppView.key d D A B t u)cs).
Theorem original G X W R V H Q S b U0 K d D A B t u y cs g
 (c:=code d D A B t u y cs)(a:=fixed W R V H Q S b c U0 K)
 (sites:CutFrames.primitive X)(fund:derives G(CutCollect.available a))(room:derives G(CutFrames.reserve X a))
 (M:derives G(model W R(Succ W)))(width:derives G(Le W b))
 (offset:derives G(ArithmeticOffsetShiftProgram.model U0 S(Succ Q)K(Succ U0)))
 (source:derives G(rr W R Tree[c;subject d D t u y]))
 (operator:forall J f p,mv G J f->derives J(rr(rn f W)(rn f R)Tree[p;tj(rn f d)(rn f D)(rn f t)(pi(rn f A)(rn f B))])->
 derives J(MeasuredRow.pack(rn f W)(rn f R)(rn f V)(rn f H)(tj(rn f d)(rn f D)(pi(rn f A)(rn f B))(U(rn f g)))p)):
 derives G(result W Q S V H d D y c).
Proof.
 pose(parts:=AppView.from_tree _ _ _ _ _ _ _ _ _ _ _ M source).
 eapply(Application.site _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(eq_reflexivity _ c)(and_left _ _ _ parts)).
 intros J f p q m shape op arg;rewrite result_ren.
 pose proof(m _ fund)as F;unfold a in F;rewrite fixed_resources in F.
 pose proof(m _ room)as B0;unfold a in B0;rewrite fixed_reserve in B0.
 pose proof(m _ M)as raw;rewrite model_rename in raw;pose proof(m _ offset)as offs;rewrite ArithmeticOffsetShiftProgram.model_rename in offs.
 pose proof(m _ (and_right _ _ _ parts))as sub;rewrite fact_rename in sub.
 exact(digits _ X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sites F B0 raw(m _ width)offs shape(operator J f p m op)arg sub).
Qed.
Print Assumptions original.
