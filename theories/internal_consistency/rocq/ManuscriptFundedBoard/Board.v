(** Source-relative geometry for the original formation cut. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptFundedBoard Require Three.
From ManuscriptCutOffset Require Bank Allocate.
From ManuscriptFormationGraph Require CutAppBase CutSpine CutFrames CutCodomain CutBranches CutCollect GraftBudget.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticContextInsertionSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tree W R c j:=(fact R(Succ W)Tree[c;j]).
Definition b W:=it 1024 W.
Definition U:=Bank.images.
Definition Q W cap:=Add(it 1024(b W))(Add cap(GraftBudget.limit(Workspace.price(b W))cap)).
Definition V W cap:=Workspace.price(Q W cap).
Definition window W R cap q d D A ds u B g S H K:=
 CutCodomain.window W R(V W cap)H(Q W cap)S(b W)cap q d D A ds u B g(U W)K.
Definition label ds D A B g:=tj ds(binary GExtend D A)B(unary TSort g).
Record ready G (e:env)c:Type:=Ready {
 setup:derives G(CutBranches.setup e);
 geometry:derives G(CutFrames.geometry e);
 syntax_floor:le G(it 1024(e 1))(e 7);
 raw_floor:le G(it 1024(e 7))(e 5);
 offset_width:derives G(Eq(e 19)(Bank.images(e 1)));
 measured:derives G(Depth.tree(e 3)(e 4)c c)
}.
Lemma q_ren W cap f:rn f(Q W cap)=Q(rn f W)(rn f cap).
Proof.
 unfold Q,GraftBudget.limit,GraftBudget.budget,Workspace.price,b;cbn [rename_term].
 rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity.
Qed.
Lemma v_ren W cap f:rn f(V W cap)=V(rn f W)(rn f cap).
Proof. unfold V,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename,q_ren;reflexivity. Qed.
Lemma label_ren ds D A B g f:rn f(label ds D A B g)=label(rn f ds)(rn f D)(rn f A)(rn f B)(rn f g).
Proof.
 unfold label;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename.
 reflexivity.
Qed.
Theorem from_tables G W R cap q d D A ds u B g c S H K
 (raw:derives G(model W R(Succ W)))(operand:derives G(tree W R q(tj d D u A)))
 (family:derives G(tree W R c(label ds D A B g)))
 (tables:derives G(Three.models(Q W cap)(V W cap)(U W)S H K)):
 ready G(window W R cap q d D A ds u B g S H K)c.
Proof.
 pose(e:=window W R cap q d D A ds u B g S H K).
 pose(dst:=and_left _ _ _ tables);pose(dim:=and_left _ _ _(and_right _ _ _ tables));pose(off:=and_right _ _ _(and_right _ _ _ tables)).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(floor:=ArithmeticAdditionCancellation.extend_right G (it 1024(b W))(Add cap(GraftBudget.limit(Workspace.price(b W))cap))).
 pose(base:=transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G(b W))floor).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(b W))base)).
 pose(vw:=ArithmeticTermTowerBounds.monotone 256 _ _ _ wq).
 pose(aux:=ArithmeticDigitBounds.extend_left G(it 1024(b W))(Add cap(GraftBudget.limit(Workspace.price(b W))cap))).
 assert(fund:derives G(CutCollect.available e)).
 { apply and_intro;[exact dst|apply and_intro;[exact dim|apply and_intro;[exact base|apply and_intro;[apply reflexive|apply and_intro]]]].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact aux].
   - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact aux]. }
 pose(tree_q:=Original.from_tree _ _ _ _ _ _ _ raw dim vw operand).
 constructor.
 - exact(and_intro _ _ _ fund(and_intro _ _ _ raw(and_intro _ _ _ operand tree_q))).
 - apply and_intro;[exact(CutAppBase.root G e q c operand family wb)|].
   do 3(apply and_intro;[apply eq_reflexivity|]);apply and_intro;[exact wb|exact off].
 - apply reflexive.
 - exact floor.
 - apply eq_reflexivity.
 - exact(Original.from_tree _ _ _ _ _ _ _ raw dim vw family).
Qed.
Theorem at_source G W R cap q d D A ds u B g c Z
 (raw:derives G(model W R(Succ W)))(operand:derives G(tree W R q(tj d D u A)))
 (family:derives G(tree W R c(label ds D A B g)))
 (use:forall J f,(forall F,derives G F->derives J(rename_formula f F))->forall S H K,
 ready J(window(rn f W)(rn f R)(rn f cap)(rn f q)(rn f d)(rn f D)(rn f A)(rn f ds)(rn f u)(rn f B)(rn f g)S H K)(rn f c)
 ->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Three.open_tables G(Q W cap)(V W cap)(U W)Z);intros J f mv S H K tables.
 apply(use J f mv S H K);apply from_tables.
 - pose proof(mv _ raw)as h;rewrite model_rename in h;exact h.
 - pose proof(mv _ operand)as h;rewrite fact_rename in h;cbn [rename_term map] in h;rewrite ArithmeticTypedSourceTreeViews.tj_rename in h;exact h.
 - pose proof(mv _ family)as h;rewrite fact_rename in h;cbn [rename_term map] in h;rewrite label_ren in h;exact h.
 - unfold U in tables;rewrite q_ren,v_ren,Allocate.images_ren in tables;exact tables.
Qed.
Print Assumptions from_tables.
Print Assumptions at_source.
