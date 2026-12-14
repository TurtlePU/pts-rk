(** An elementary bank for two judgments in arbitrary given raw, six and
    label models. There is no segmented tower in the source assumptions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticIteratedEnvironmentBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptCompactHit Require Prepared.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionWalk Require Services.
From ManuscriptReachPrice Require Geometry.
From ManuscriptDeletionAllocation Require Schedule Tables Endpoint.
From ManuscriptReachSetup Require Models Source Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition base W V L:=Add(Add W V)L.
Definition middle B:=it 256 B.
Record destination (p:env) : Type := {
 raw_width:p 12=Room.raw(p 30);
 six_width:p 14=Room.six(p 30);
 label_width:p 16=Room.marks(p 30);
 payload:p 20=it 1088(p 30);
 credit_width:p 21=p 20;
 trace_width:p 23=p 14
}.
Lemma first_bill G B:le G(Supply.price(Source.wide B))(middle B).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Supply.price(Var 0)) G (fun _=>Source.wide B)
 (Source.wide B)(fun _=>reflexive _ _))as bill.
 eapply transitive;[exact bill|];unfold Source.wide,middle;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;assert(ArithmeticTermTowerBounds.height(Supply.price(Var 0))<=16)by(vm_compute;lia);lia.
Qed.
Lemma prepare G B Z
 (use:forall J f,mv G J f->forall p,p 30=middle(rn f B)->
 Endpoint.prices J p(rn f B)->destination p->Prepared.bank J p(Tables.bill(p 30))->Models.source J p->
 Models.receiver J p->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Models.allocate G B);intros J f m P H K raw_cost six_cost lab_cost src.
 pose(b:=rn f B);pose(mid:=middle b);pose(fee:=first_bill J b).
 pose(w:=transitive _ _ _ _ (Prepared.width_price J(Source.wide b))fee).
 pose(s:=ArithmeticTermTowerBounds.increasing 256 J b).
 pose(cost:=transitive _ _ _ _(ArithmeticIteratedEnvironmentBounds.capacity_monotone J _ _
  (ArithmeticTermTowerBounds.increasing 112 J b))fee).
 eapply(ManuscriptDeletionAllocation.Endpoint.allocate J mid b H(Source.wide b)P b K _ w s
  (Models.raw src)(Models.six src)(Models.labels src)).
 intros I g l R a T;cbv zeta;intros paid old fixed fees widths ready.
 pose(p:=Schedule.params(rn g mid)(rn g b)(rn g H)(rn g(Source.wide b))(rn g P)(rn g b)(rn g K)R a T).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Supply.join _ _ _ _ _ m l)p).
 - change(rn g(middle(rn f B))=middle(rn (fun i=>g(f i))B)).
   unfold middle;rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp;reflexivity.
 - constructor.
   + apply rename_term_comp.
   + apply Source.wide_ren.
   + apply rename_term_comp.
   + exact(l _ s).
   + exact(l _ w).
   + exact(l _ (transitive _ _ _ _ six_cost cost)).
   + exact(l _ (transitive _ _ _ _ raw_cost fee)).
   + exact(l _ (transitive _ _ _ _ lab_cost cost)).
   + apply Geometry.scheduled;[exact(l _ s)|].
     change(le I(Source.wide(rn g b))(rn g(Source.wide b)));rewrite Source.wide_ren;apply reflexive.
 - constructor;reflexivity.
 - constructor;assumption.
 - exact(Models.move _ _ _ _ _ _ _ _ _ l src).
 - constructor.
   + exact(LookupBanks.model_at(Services.raw_banks _ p fixed)10 ltac:(cbn;tauto)).
   + exact(Services.receiver _ p 0 _ eq_refl fixed).
   + exact(Services.receiver _ p 1 _ eq_refl fixed).
Qed.
(** Source facts are identified by their literal operation and argument list.
    The two projections give the widened original and the final raw receiver. *)
Definition raw_rows G p W R:=forall op xs,derives G(fact R(Succ W)op xs)->
 (derives G(fact(p 2)(Succ(p 3))op xs)*derives G(fact(p 13)(Succ(p 12))op xs))%type.
Theorem allocate G W R V H L K body operand Z
 (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (six:derives G(ManuscriptArithmeticTyping.TypingProgram.model V R(Succ W)H))
 (lab:derives G(ManuscriptPassLabels.CertificateLabels.model L K))
 (body_row:derives G(Models.row V H L K body))(operand_row:derives G(Models.row V H L K operand))
 (use:forall J f,mv G J f->forall p,p 30=middle(rn f(base W V L))->
 Endpoint.prices J p(rn f(base W V L))->destination p->Prepared.bank J p(Tables.bill(p 30))->
 Models.source J p->Models.receiver J p->raw_rows J p(rn f W)(rn f R)->
 derives J(Prepared.judgment p(act f body))->derives J(Prepared.judgment p(act f operand))->
 derives J(Models.row(p 14)(p 15)(p 16)(p 17)(act f operand))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(B:=base W V L).
 assert(w:le G W B)by(eapply transitive;apply ArithmeticAdditionCancellation.extend_right).
 assert(v:le G V B)by(eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]).
 assert(k:le G L B)by(apply ArithmeticDigitBounds.extend_left).
 eapply(prepare G B);intros J f m p mid paid dest bank src dst.
 pose(donor:=Models.move _ _ _ _ _ _ _ _ _ m(Models.Build_models _ _ _ _ _ _ _ raw six lab)).
 pose(b:=rn f B).
 assert(w0:le J(rn f W)(p 3)).
 { rewrite(Endpoint.raw_width _ _ _ paid),(Endpoint.six_width _ _ _ paid).
   eapply transitive;[exact(m _ w)|apply ArithmeticTermTowerBounds.increasing]. }
 assert(v0:le J(rn f V)(p 0))by(rewrite(Endpoint.six_width _ _ _ paid);exact(m _ v)).
 assert(k0:le J(rn f L)(p 18))by(rewrite(Endpoint.label_width _ _ _ paid);exact(m _ k)).
 pose(bounds:=Services.raw_banks _ p(Prepared.fixed _ _ _ bank)).
 pose(wr:=transitive _ _ _ _ w0(transitive _ _ _ _ (LookupBanks.sz _ _ bounds)(LookupBanks.zw _ _ bounds))).
 pose(vr:=transitive _ _ _ _ v0(Services.receiver _ p 10 _ eq_refl (Prepared.fixed _ _ _ bank))).
 assert(kr:le J(rn f L)(p 16)).
 { eapply transitive;[exact(m _ k)|]. rewrite <-(Endpoint.six_width _ _ _ paid).
   eapply transitive;[exact(Endpoint.six_fits _ _ _ paid)|].
   eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 1792)|].
   exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(Prepared.widths _ _ _ bank))))). }
 pose(body1:=Models.move_row _ _ _ _ _ _ _ _ m body_row).
 pose(arg:=Models.move_row _ _ _ _ _ _ _ _ m operand_row).
 apply(use J f m p mid paid dest bank src dst).
 - intros op xs h;split;[exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs w0(Models.raw donor)(Models.raw src)h)|
  exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs wr(Models.raw donor)(Models.raw dst)h)].
 - exact(Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ donor src w0 v0 k0 body1).
 - exact(Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ donor src w0 v0 k0 arg).
 - exact(Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ donor dst wr vr kr arg).
Qed.
Print Assumptions prepare.
Print Assumptions allocate.
