(** Open the codomain replay at its actual context witness. The additional
    registers carry the prescribed taggers and observation tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin
 ArithmeticTypedSourceTreeViews ArithmeticTypedVariable ArithmeticTermTowerBounds
 ArithmeticModelCarrier ArithmeticAdditionOrder ArithmeticDigitBounds.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutBranches CutCollect
 CutState GraftBudget ProductRows.
From ManuscriptFundedFrame Require Frame.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr e op xs:=(fact(e 2)(Succ(e 1))op xs).

Definition window W R V H Q S b cap q d D A ds u B g U K (extra:env) i:=
 if Nat.ltb i 21 then CutCodomain.window W R V H Q S b cap q d D A ds u B g U K i else extra i.

Definition request (e:env)c h y p:=CutRequests.fields c(CutCodomain.old e)h
 (CutCodomain.dest e y)y p(CutCodomain.context e)p.

Theorem from_trees G W R V H Q S b cap q d D A ds u B g U K extra c h y Z
 (e:=window W R V H Q S b cap q d D A ds u B g U K extra)
 (raw:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available e))(width:le G W b)
 (operand:derives G(rr e Tree[q;tj d D u A]))(family:derives G(rr e Tree[c;CutCodomain.old e]))
 (measured:derives G(Depth.tree V H c h))(sub:derives G(rr e Substitute[Zero;u;B;y]))
 (paid:le G(CutCodomain.root_cost q h)cap)
 (use:forall J f,mv G J f -> forall p,
  let ee:=act f e in let v:=request ee(rn f c)(rn f h)(rn f y)p in
  derives J(CutBranches.setup ee) -> CutRequests.fit J ee v ->
  derives J(CutState.ready Frame.rel true ee v(rn f(CutCodomain.root_cost q h))) ->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(dst:=and_left _ _ _ fund). pose(dim:=and_left _ _ _(and_right _ _ _ fund)).
 pose(rooms:=and_right _ _ _(and_right _ _ _ fund)).
 pose(bQ:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)(and_left _ _ _ rooms)).
 pose(wQ:=transitive _ _ _ _ width bQ).
 pose(capQ:=and_left _ _ _(and_right _ _ _(and_right _ _ _ rooms))).
 pose(donor:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ wQ)(and_left _ _ _(and_right _ _ _ rooms))).
 pose(qdepth:=Original.from_tree _ _ _ _ _ _ _ raw dim donor operand).
 assert(setup:derives G(CutBranches.setup e)) by exact(and_intro _ _ _ fund(and_intro _ _ _ raw(and_intro _ _ _ operand qdepth))).
 pose(fields:=CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
 pose(grade:=CutCodomain.payload _ _ _ (snd(CutCodomain.label_fields _ _ _ _ _ _ _ _ family))).
 pose(reg:=fun i=>nth i[d;D;y;g]Zero).
 assert(small:Workspace.small G reg b).
 { intros [|[|[|[|i]]]];try(destruct i;apply zero). all:eapply transitive;[|exact width];
   first[exact(fst(fst fields))|exact(snd(fst fields))|exact grade|exact(Workspace.field _ _ _ _ _ 3 sub)]. }
 pose(lbl:=Workspace.pay G(tj(Var 0)(Var 1)(Var 2)(unary TSort(Var 3)))reg b ltac:(vm_compute;lia)small).
 rewrite ProductRows.tj_sub,ArithmeticTypedVariable.unary_subst in lbl.
 assert(target:le G(CutCodomain.dest e y)Q)by exact(transitive _ _ _ _ lbl(and_left _ _ _ rooms)).
 pose(ctx:=ArithmeticTypedSourceContextOrigin.present G W R q ArithmeticTypedSourceContextOrigin.type_case d D(pair_term u A)raw operand).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ ctx);intros J f p move pq src.
 pose proof(move _ setup)as setup';rewrite CutBranches.setup_ren in setup'.
 pose proof(move _ raw)as srcmodel;rewrite model_rename in srcmodel.
 pose proof(move _ dst)as out;rewrite model_rename in out.
 pose proof(move _ dim)as depth;rewrite Depth.model_ren in depth.
 pose proof(move _ donor)as fee;change(le J(Workspace.price(rn f W))(rn f V))in fee.
 pose(actual:=Original.from_tree _ _ _ _ _ _ _ srcmodel depth fee src).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree _ (move _ wQ)srcmodel out src).
 pose(paid_p:=transitive _ _ _ _ pq(move _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 operand)
  (transitive _ _ _ _ width(ArithmeticTermTowerBounds.increasing 256 G b))))).
 assert(stored:derives J(CutState.stored(act f e)(CutCodomain.context(act f e))p p))
  by exact(and_intro _ _ _ (GraftBudget.raw _ _ p _ paid_p)(and_intro _ _ _ copy actual)).
 pose proof(move _ family)as body;rewrite fact_rename in body;cbn [map]in body;rewrite CutCodomain.old_ren in body.
 pose proof(move _ measured)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht.
 pose proof(move _ sub)as cut;rewrite fact_rename in cut;cbn [map]in cut.
 apply(use J f move p setup').
 - intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia.
   + exact(move _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 family)wQ)).
   + change(le J(CutCodomain.old(act f e))(rn f Q)). rewrite <-CutCodomain.old_ren.
     exact(move _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 family)wQ)).
   + exact(move _ (transitive _ _ _ _ (CutCodomain.below_charge G q h)(transitive _ _ _ _ paid capQ))).
   + change(le J(CutCodomain.dest(act f e)(rn f y))(rn f Q)). rewrite <-CutCodomain.dest_ren. exact(move _ target).
   + exact(move _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 sub)wQ)).
   + exact(Workspace.field _ _ _ _ _ 0 copy).
   + exact(Workspace.field _ _ _ _ _ 1 copy).
   + exact(Workspace.field _ _ _ _ _ 0 copy).
 - exact(CutRequests.assembled J Frame.rel true (act f e) _ _ _ _ _ _ _ _ _ (CutCodomain.ready_at J Frame.opened (act f e) _ cut)
     body ht stored (ArithmeticAdditionOrder.left_monotone _ _ _ (Mul(Add(numeral 2)(rn f q))(rn f h))pq)(move _ paid)).
Qed.
Print Assumptions from_trees.
