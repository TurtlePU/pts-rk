(** Convert one coherent physical tag offset into the caller's original Shift.
    The scratch scope and the completion are priced solely from the old checker. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptArithmeticElaboration Require PassScopeInduction PassScopePacket PassScopeStep.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticPairDeductions
 ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticTypedSourceTreeViews ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation graph X W R K := (ArithmeticOffsetShiftProgram.model X R(Succ W)K(Succ X)).
Local Abbreviation edge X K := (ArithmeticOffsetShiftProgram.fact K(Succ X)).
Definition scope W:=ArithmeticScopeCarrier.scope_limit(Storage.ceiling W).
Definition bill W:=Recover.completion(scope W).
Definition levels:=ArithmeticTermTowerBounds.height(bill(Var 0)).
Lemma scope_ren W f:rn f(scope W)=scope(rn f W).
Proof. unfold scope;rewrite ArithmeticScopeCarrier.scope_limit_rename,TagPackets.ceiling_ren;reflexivity. Qed.
Lemma bill_ren W f:rn f(bill W)=bill(rn f W).
Proof. unfold bill;rewrite Recover.completion_ren,scope_ren;reflexivity. Qed.
Theorem write G W R H P O V K U S p d D t T n x l y
 (src:derives G(raw W R))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (old:derives G(raw P O))(offset:derives G(graph V P O K))(dst:derives G(raw U S))
 (space:derives G(Le(bill W)U))(tree:derives G(row W R Tree[p;tj d D t T]))
 (depth:derives G(row W R Natural[d;n]))(actual:derives G(TagPackets.ready_formula W H p x l))
 (taken:derives G(edge V K Zero(Succ Zero)x y)):derives G(row U S Shift[Zero;x;y]).
Proof.
 eapply(OriginalPackets.at_model G(scope W));intros J f A m _ scoped;rewrite scope_ren in scoped.
 pose proof(m _ src)as raw';rewrite model_rename in raw'.
 pose proof(m _ tree)as tr;pose proof(m _ depth)as dn;rewrite fact_rename in tr,dn;
 cbn [map]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
 pose proof(m _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose(md:=and_intro _ _ _ tg(and_intro _ _ _ scoped(reflexive J(scope(rn f W))))).
 eapply(PassScopePacket.open_fields _ _ _ _ _ _ _ _ (PassScopeInduction.from_tree _ _ _ _ _ _ _ _ _ _ _ _ raw' md tr dn)).
 intros I g mg full marks fields;rewrite !fact_rename;cbn [map rename_term].
 pose proof(mg _ (m _ actual))as a;rewrite !TagPackets.formula_ren in a.
 pose proof(mg _ tg)as tt;rewrite TagInductionRules.model_ren in tt.
 pose(eq:=and_left _ _ _(TaggerFunction.unique _ _ _ _ _ _ _ _ tt(and_left _ _ _(and_left _ _ _ fields))(and_left _ _ _ a))).
 pose proof(mg _ (m _ taken))as path;rewrite !ArithmeticOffsetShiftProgram.fact_rename in path.
 pose proof(mg _ scoped)as source;pose proof(mg _ (m _ old))as rr;pose proof(mg _ (m _ dst))as dest;rewrite model_rename in source;rewrite !model_rename in rr;rewrite !model_rename in dest.
 pose proof(mg _ (m _ offset))as graph';rewrite !ArithmeticOffsetShiftProgram.model_rename in graph'.
 pose proof(mg _ (m _ space))as fee;cbn [rename_formula]in fee;rewrite !bill_ren in fee.
 rewrite scope_ren in source.
 pose(sf:=and_left _ _ _(and_right _ _ _ fields)).
 pose(sx:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq sf).
 rewrite scope_ren in sx.
 assert(one:derives I(Le(Succ Zero)(scope(rn g(rn f W))))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticPairDeductions.left_bound]. }
 pose(got:=Recover.from_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ source rr graph' dest fee one(zero _ _)sx path).
 exact(imp_elim _ _ _ (and_right _ _ _(and_right _ _ _ got))(eq_reflexivity _ _)).
Qed.
Print Assumptions write.
