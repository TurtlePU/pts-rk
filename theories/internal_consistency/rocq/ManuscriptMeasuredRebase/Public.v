(** Allocate both replay boards and publish the unchanged original wires. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRebase Require Insertion Converted Splice Endpoint Price.
From ManuscriptMeasuredRoot Require Start Root Intake Endpoint.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFormationOperator Require Side Tiles.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptCutOffset Require Allocate Bank Price.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedSourceApplicationRules ArithmeticScopeCarrier ArithmeticFiniteSetActions.
From ManuscriptFormationStages Require StagePrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation out:=ManuscriptMeasuredRebase.Endpoint.output.
Local Abbreviation fee:=ManuscriptMeasuredRebase.Endpoint.fee.
Local Abbreviation px:=Workspace.price.
Definition Q B cap:=Board.Q(px B)cap.
Definition V' B cap:=Board.V(px B)cap.
Definition first B cap S H K:=Three.models(Q B cap)(V' B cap)(Board.U(px B))S H K.
Record inputs G B R V H (a:env) d c h x t y u:Type:=Inputs {
 site:ManuscriptStandaloneWeak.Site.rows G(px B)R V H a;raw:derives G(model(px B)R(Succ(px B)));dim:derives G(Depth.model V H);
 depth_room:le G V(px B);fields:forall i,i<17->le G(a i)B;
 signed:derives G(row(px B)R Tree[d;ej(a 0)(a 1)(a 9)(a 4)(U(a 5))]);
 typed:derives G(row(px B)R Tree[c;tj(a 3)(ext(a 1)(a 9))x t]);height:derives G(Depth.tree V H c h);
 left_scope:derives G(row(px B)R Scope[Succ(a 2);x]);right_scope:derives G(row(px B)R Scope[Succ(a 2);t]);
 left_shift:derives G(row(px B)R Shift[Succ Zero;x;y]);right_shift:derives G(row(px B)R Shift[Succ Zero;t;u])
}.
Lemma q_ren B c f:rn f(Q B c)=Q(rn f B)(rn f c).
Proof. unfold Q,px;rewrite Board.q_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma first_ren B c S H K f:rename_formula f(first B c S H K)=first(rn f B)(rn f c)(rn f S)(rn f H)(rn f K).
Proof. unfold first,Q,V',Three.models;cbn [rename_formula];rewrite model_rename,Depth.model_ren,ArithmeticOffsetShiftProgram.model_rename,Board.q_ren,Board.v_ren.
 unfold Board.U,px;rewrite Allocate.images_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma out_ren a x t f:rn f(out a x t)=out(act f a)(rn f x)(rn f t).
Proof. unfold out;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma move G J f B R V H a d c h x t y u (m:mv G J f)(D:inputs G B R V H a d c h x t y u):
 inputs J(rn f B)(rn f R)(rn f V)(rn f H)(act f a)(rn f d)(rn f c)(rn f h)(rn f x)(rn f t)(rn f y)(rn f u).
Proof.
 destruct D as [s raw dim vr fit signed body measured xs ts sx st].
 pose(s':=ManuscriptStandaloneWeak.Site.move _ _ _ _ _ _ _ _ m s);unfold px in s';rewrite ArithmeticTermTowerBounds.iterate_rename in s'.
 constructor;[exact s'| | | |intros i hi;exact(m _ (fit i hi))| | | | | | |].
 Local Ltac carry m d:=let a:=fresh in pose proof(m _ d)as a;
 repeat first[rewrite model_rename in a|rewrite Depth.model_ren in a|rewrite fact_rename in a|
 progress unfold Depth.tree,Depth.row in a|rewrite ArithmeticTypedSourceTreeViews.tj_rename in a|
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in a|rewrite ArithmeticBinaryConstructors.binary_rename in a|
 rewrite ArithmeticArgumentPruning.unary_rename in a|progress unfold px in a|rewrite ArithmeticTermTowerBounds.iterate_rename in a|
 progress cbn[rename_formula rename_term map]in a];exact a.
 all:first[carry m raw|carry m dim|carry m vr|carry m signed|carry m body|carry m measured|carry m xs|carry m ts|carry m sx|carry m st].
Qed.
Theorem at_tables G B R V H a d c h x t y u cap S T K cap2 M F N
 (D:inputs G B R V H a d c h x t y u)(one:derives G(first B cap S T K))
 (two:derives G(Three.models(Start.raw_width(Q B cap)cap2)(Start.depth_width(Q B cap)cap2)(Board.U(Q B cap))M F N))
 (bh:le G(Insertion.ceiling a h)cap)(vh:le G(Converted.height a d)cap)(total:le G(fee a d h)cap2):
 derives G(MeasuredRow.pack(Start.raw_width(Q B cap)cap2)M(Start.depth_width(Q B cap)cap2)F(out a x t)(fee a d h)).
Proof.
 set(W:=px B). pose(funds:=Tiles.ready G W R cap S T K one).
 pose(Q0:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))(and_left _ _ _(and_right _ _ _(and_right _ _ _ funds)))).
 eapply(Allocate.with_bank G W(Q B cap)S _ (and_left _ _ _ one)(transitive _ _ _ _ (ManuscriptCutOffset.Price.scheduled _ _)Q0)).
 intros J f m v bank;rewrite MeasuredRow.ren,Root.q_ren,Root.v_ren,q_ren,out_ren.
 destruct(move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)as [s raw dim rd fit eqn old ht xs ts sx st].
 pose proof(m _ one)as first';rewrite first_ren in first'.
 pose(second:=Splice.bank_move _ _ _ _ _ _ _ _ m two);rewrite q_ren in second.
 unfold W,px,Q in bank;rewrite Board.q_ren,!ArithmeticTermTowerBounds.iterate_rename in bank.
 exact(ManuscriptMeasuredRebase.Endpoint.from_rows J _ _ _ _ (act f a) _ _ _ _ v _ _ _ _ _ _ _ _ _ _ _
   s raw dim rd fit first' bank second eqn old ht xs ts sx st(m _ bh)(m _ vh)(m _ total)).
Qed.
Theorem at_first G B R V H a d c h x t y u cap S T K cap2 z
 (D:inputs G B R V H a d c h x t y u)(one:derives G(first B cap S T K))
 (bh:le G(Insertion.ceiling a h)cap)(vh:le G(Converted.height a d)cap)(total:le G(fee a d h)cap2)
 (space:le G(Planning.allowance(Q B cap)cap2)z):
 derives G(Side.saved z(out a x t)(fee a d h)).
Proof.
 eapply(ManuscriptMeasuredRoot.Endpoint.at_fee _ _ _ _ _ _ space);intros J f m M F N bank.
 rewrite q_ren in bank. rewrite out_ren.
 pose proof(m _ one)as first';rewrite first_ren in first'.
 exact(at_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)first' bank(m _ bh)(m _ vh)(m _ total)).
Qed.
Theorem from_rows G B R V H a d c h x t y u cap cap2 z
 (D:inputs G B R V H a d c h x t y u)
 (bh:le G(Insertion.ceiling a h)cap)(vh:le G(Converted.height a d)cap)(total:le G(fee a d h)cap2)
 (space:le G(Planning.allowance(Q B cap)cap2)z):
 derives G(Side.saved z(out a x t)(fee a d h)).
Proof.
 eapply(Tiles.open_tables G(Q B cap)(V' B cap)(Board.U(px B)));intros J f m S T K sb tb bank.
 unfold Q,V',Board.U,px in bank;rewrite Board.q_ren,Board.v_ren,Allocate.images_ren,ArithmeticTermTowerBounds.iterate_rename in bank.
 rewrite Side.moved,out_ren. pose proof(m _ space)as lim;cbn[rename_formula]in lim;unfold Planning.allowance in lim;
 rewrite ArithmeticScopeCarrier.scope_limit_rename in lim. unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity in lim;cbn [rename_term]in lim;rewrite Board.v_ren in lim.
 unfold Planning.inflate in lim;cbn [rename_term]in lim;rewrite q_ren in lim.
 exact(at_first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)bank(m _ bh)(m _ vh)(m _ total)lim).
Qed.
Print Assumptions from_rows.
