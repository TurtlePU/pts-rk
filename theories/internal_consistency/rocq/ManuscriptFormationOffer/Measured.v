(** Publish a generated formation in the common original checker, depth table
    and subject tagger. The original source proof remains its height allowance. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require Storage TagPackets.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticLocalAssignments ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation raw W R:=(model W R(Succ W)).
Definition charge W c:=Add(Add W(Storage.ceiling W))c.
Definition data(e a:env):=And(Faithful.formed(e 0)(e 1)(e 2)(e 5)(e 6)(e 7)(a 0)(a 1)(a 2)(a 3)(a 4))
 (And(Depth.tree(e 3)(e 4)(a 1)(a 5))(Le(a 5)(e 8))).
Definition template:=data(fun i=>Var(6+i))Var.
Definition result(e:env):=RoundLogic.locals 6(charge(e 0)(e 8))template(RoundLogic.front 9 e)(fun _=>Zero).
Lemma moved e f:rename_formula f(result e)=result(act f e).
Proof. unfold result,charge;rewrite RoundLogic.locals_ren;cbn[rename_term];rewrite TagPackets.ceiling_ren;reflexivity. Qed.
Lemma literal e a:RoundLogic.call template(RoundLogic.front 6 a++RoundLogic.front 9 e)(fun _=>Zero)=data e a.
Proof.
 unfold RoundLogic.call,template,data,Faithful.formed,Depth.tree,Depth.row;cbn[subst_formula];
 rewrite !fact_subst,TagPackets.formula_sub;cbn[map subst_term];unfold tj;
 repeat rewrite ?ArithmeticTypedVariable.unary_subst,?ArithmeticCallSyntax.pair_subst;reflexivity.
Qed.
Definition fields a p A l g h i:=nth i[a;p;A;l;g;h]Zero.
Theorem put G e a p A l g h
 (formed:derives G(Faithful.formed(e 0)(e 1)(e 2)(e 5)(e 6)(e 7)a p A l g))
 (measured:derives G(Depth.tree(e 3)(e 4)p h))(bound:derives G(Le h(e 8))):derives G(result e).
Proof.
 pose(orig:=and_left _ _ _ formed);pose(num:=and_left _ _ _(and_right _ _ _ formed)).
 pose(tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ formed))).
 pose(width:=ArithmeticAdditionCancellation.extend_right G(e 0)(Storage.ceiling(e 0))).
 pose(tags:=ArithmeticDigitBounds.extend_left G(e 0)(Storage.ceiling(e 0))).
 pose(both:=ArithmeticAdditionCancellation.extend_right G(Add(e 0)(Storage.ceiling(e 0)))(e 8)).
 eapply(RoundLogic.introduce G 6 _ template _ _ (fields a p A l g h)).
 - intros [|[|[|[|[|[|i]]]]]] lt;try lia;unfold fields;cbn[nth].
   all:first[exact(transitive _ _ _ _ bound(ArithmeticDigitBounds.extend_left G _ _))|
    eapply transitive;[|exact(transitive _ _ _ _ width both)];first[exact(Workspace.field _ _ _ _ _ 0 num)|
      exact(Workspace.field _ _ _ _ _ 1 num)|exact(Workspace.field _ _ _ _ _ 0 orig)]|
    eapply transitive;[|exact(transitive _ _ _ _ tags both)];first[exact(Workspace.field _ _ _ _ _ 1 tag)|exact(Workspace.field _ _ _ _ _ 2 tag)]].
 - rewrite literal;exact(and_intro _ _ _ formed(and_intro _ _ _ measured bound)).
Qed.
Theorem read G e Z (has:derives G(result e))
 (use:forall J f,mv G J f->forall a,derives J(data(act f e)a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RoundLogic.eliminate _ 6 _ template _ _ _ has);intros J f move a fits rows.
 change(derives J(RoundLogic.call template(RoundLogic.front 6 a++RoundLogic.front 9(act f e))(fun _=>Zero)))in rows;rewrite literal in rows;exact(use _ _ move _ rows).
Qed.
Print Assumptions put.
Print Assumptions read.
