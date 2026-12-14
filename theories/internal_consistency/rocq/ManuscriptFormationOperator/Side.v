(** An endpoint of an original equality may inhabit its own checker.  Store
    the smaller packet bound used for subsequent grade and scope recovery. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Packet Reserve.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require PacketRows.
From PTSrk.SelfConsistency Require Import ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticScopeCarrier ArithmeticArgumentPruning
 ArithmeticTypedSourceTreeViews ArithmeticTreeCodes ArithmeticOrderDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit.
Definition data j c (a:env):=And(model(a 0)(a 1)(Succ(a 0)))
 (And(Depth.model(a 2)(a 3))(MeasuredRow.pack(a 0)(a 1)(a 2)(a 3)j c)).
Definition template:=data(Var 4)(Var 5)Var.
Definition inside z j c:=RoundLogic.locals 4 z template[j;c](fun _=>Zero).
Definition outer:=And(Le(scope(Var 0))(Var 1))(inside(Var 0)(Var 2)(Var 3)).
Definition saved z j c:=RoundLogic.locals 1 z outer[z;j;c](fun _=>Zero).
Lemma moved z j c f:rename_formula f(saved z j c)=saved(rn f z)(rn f j)(rn f c).
Proof. unfold saved;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma applied z j c s:subst_formula s(saved z j c)=saved(subst_term s z)(subst_term s j)(subst_term s c).
Proof. unfold saved;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma small z j c:bounded(saved z j c).
Proof. apply RoundLogic.locals_bounded,bounded_and;[constructor|apply RoundLogic.locals_bounded].
 unfold template,data;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply bounded_and];
 [apply(ArithmeticLeastModelSubstitution.least_bounded _ _ _ (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _))|apply MeasuredRow.bounded_pack].
Qed.
Lemma fields j c a:RoundLogic.call template(RoundLogic.front 4 a++[j;c])(fun _=>Zero)=data j c a.
Proof. unfold RoundLogic.call,template,data;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,Depth.model_sub.
 unfold MeasuredRow.pack at 1;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma frame z j c w:RoundLogic.call outer(RoundLogic.front 1 w++[z;j;c])(fun _=>Zero)=And(Le(scope(w 0))z)(inside(w 0)j c).
Proof. unfold RoundLogic.call,outer,inside;cbn [subst_formula];rewrite ArithmeticScopeCarrier.scope_limit_subst,RoundLogic.locals_sub;reflexivity. Qed.
Theorem put G z j c inner a (room:le G(scope inner)z)(fits:forall i,i<4->le G(a i)inner)
 (rows:derives G(data j c a)):derives G(saved z j c).
Proof. eapply(RoundLogic.introduce G 1 _ _ _ _ (fun _=>inner));[intros;exact(ArithmeticScopeCarrier.carrier_bound _ _ _ room)|].
 rewrite frame;apply and_intro;[exact room|]. eapply(RoundLogic.introduce G 4 _ _ _ _ a fits);rewrite fields;exact rows. Qed.
Lemma open_frame G z j c Z (old:derives G(saved z j c))
 (use:forall J f,mv G J f->forall inner,le J(scope inner)(rn f z)->derives J(inside inner(rn f j)(rn f c))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 1 _ _ _ _ _ old);intros J f m w fits rows;cbn[map]in rows;rewrite frame in rows.
 exact(use _ _ m (w 0)(and_left _ _ _ rows)(and_right _ _ _ rows)). Qed.
Lemma read G z j c Z (old:derives G(inside z j c))
 (use:forall J f,mv G J f->forall a,(forall i,i<4->le J(a i)(rn f z))->derives J(data(rn f j)(rn f c)a)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ old);intros J f m w fits rows;cbn[map]in rows;rewrite fields in rows;exact(use _ _ m w fits rows). Qed.
Lemma height G W R V H j c C (inc:le G c C)(r:derives G(MeasuredRow.pack W R V H j c)):
 derives G(MeasuredRow.pack W R V H j C).
Proof. eapply(MeasuredRow.take _ _ _ _ _ _ _ _ r);intros J f p h m row dep paid;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ p h row dep(transitive _ _ _ _ paid(m _ inc))). Qed.
Theorem grow G z Z0 j c C (size:le G z Z0)(clock:le G c C)(old:derives G(saved z j c)):derives G(saved Z0 j C).
Proof. eapply(open_frame _ _ _ _ _ old);intros J f m inner room rows;rewrite moved.
 eapply(read _ _ _ _ _ rows);intros I g u a fits data0;rewrite moved.
 pose proof(u _ room)as fee;cbn [rename_formula]in fee;rewrite ArithmeticScopeCarrier.scope_limit_rename in fee.
 apply(put _ _ _ _ (rn g inner)a(transitive _ _ _ _ fee(u _ (m _ size)))fits).
 exact(and_intro _ _ _ (and_left _ _ _ data0)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ data0))
  (height _ _ _ _ _ _ _ _ (u _ (m _ clock))(and_right _ _ _(and_right _ _ _ data0))))).
Qed.
Theorem classify G z Z0 d D T g c C (size:le G z Z0)(clock:le G c C)
 (old:derives G(saved z(tj d D T(unary TSort g))c)):derives G(Reserve.typed Z0 d D T C).
Proof.
 eapply(open_frame _ _ _ _ _ old);intros J f m inner room rows;rewrite Reserve.moved.
 eapply(Reserve.put _ _ _ _ _ _ inner(transitive _ _ _ _ room(m _ size))).
 eapply(read _ _ _ _ _ rows);intros I l u a fits data0;rewrite Packet.moved.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in data0;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in data0.
 pose(raw:=and_left _ _ _ data0). pose(dim:=and_left _ _ _(and_right _ _ _ data0)).
 pose(form:=and_right _ _ _(and_right _ _ _ data0)).
 pose(g0:=rn l(rn f g)).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ form);intros K k v h move tree depth paid;rewrite Packet.moved.
 pose(b:=fun i=>nth i[rn k(a 0);rn k(a 1);rn k(a 2);rn k(a 3);rn k g0]Zero).
 assert(rank:le K(rn k g0)(rn k(a 0))).
 { pose proof(Workspace.field _ _ _ _ _ 1 tree)as label;cbn[nth]in label.
   rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in label.
   unfold tj,unary in label;unfold g0;PacketRows.component label. }
 eapply(Packet.put _ _ _ _ _ _ b).
 - intros [|[|[|[|[|i]]]]] valid;try lia;cbn [b nth];first[exact(move _ (fits 0 ltac:(lia)))|exact(move _ (fits 1 ltac:(lia)))|
   exact(move _ (fits 2 ltac:(lia)))|exact(move _ (fits 3 ltac:(lia)))|exact(transitive _ _ _ _ rank(move _ (fits 0 ltac:(lia))))].
 - pose proof(move _ raw)as src;rewrite model_rename in src. pose proof(move _ dim)as target;rewrite Depth.model_ren in target.
   unfold Packet.data;apply and_intro;[exact src|apply and_intro;[exact target|]].
   eapply MeasuredRow.put;[|exact depth|exact(transitive _ _ _ _ paid(move _ (u _ (m _ clock))))].
   rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tree;exact tree.
Qed.
Print Assumptions classify.
