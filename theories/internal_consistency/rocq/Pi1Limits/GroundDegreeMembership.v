(** Install the freely chosen finite motive and its q branch proofs. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive
 DirectRFiniteTables DirectRBinaryTables DirectRFiniteObservations DirectRFiniteCertificates DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData DirectRFiniteBinaryDomain.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreePointTyping GroundDegreeMotive
 GroundDegreeSplit GroundDegreeHorn GroundDegreeAdmission.
Import ListNotations Codes Core Structural NegativeLogic Positive FiniteTables
 FiniteObservations FiniteCertificates.
Unset Implicit Arguments.

Definition term_family:=forall k,(nat->Term nat k)->Term nat k.
Definition stable(F:term_family):=forall k rho id,14<=id->F(S k)(under id rho)=shift(F k rho).
Definition point_type {k} q (rho:nat->Term nat k) j:=app(rho 14)(lift_closed(point q j)).
Definition branches js q t:=fold_right(fun j b=>lambda(16+j)(call(name 14)(at_point q j)) b)t js.
Lemma points_shift {k} (rho:nat->Term nat k) q id j :id<>14 ->
 shift(point_type q rho j)=point_type q (under id rho)j.
Proof. intro ne;unfold point_type,under,shift;rewrite rename_application,rename_lift_closed.
 assert((14=?id)=false)as diff by(apply Nat.eqb_neq;lia);now rewrite diff. Qed.
Lemma add_point {k} (G:Ctx nat k) q rho pre j : ~In j pre ->provides G q rho pre ->
 provides (G & point_type q rho j) q (under (16+j)rho)(j::pre).
Proof. intros fresh ledger u [<-|old].
 - pose proof (tV (G & point_type q rho j) fzero)as typed.
   change (Typed (G & point_type q rho j) V0(shift(point_type q rho j))) in typed.
   rewrite (points_shift _ _ (16+j) _ ltac:(lia)) in typed;unfold under at 1;rewrite Nat.eqb_refl;apply typed.
 - eapply provide_next;[lia|intros t it eq;apply fresh;replace j with t by lia;exact it|assumption|assumption].
Qed.
Definition conclusion {k} rho (F:term_family) :=app(rho 14)(F k rho).
Lemma branch_lams q F t todo pre js k (G:Ctx nat k) rho:
 stable F->NoDup js ->(forall i,In i js -> ~In i pre)->
 wires G q rho todo->function_at G q rho->provides G q rho pre->
 (forall m (D:Ctx nat m) eta,wires D q eta todo->function_at D q eta->provides D q eta(js++pre)->
 Typed D(scoped eta t)(conclusion eta F))->
 Typed G(scoped rho(branches js q t))(Arrows(map(point_type q rho)js)(conclusion rho F)).
Proof.
 intros natural;revert k G rho pre;induction js as [|j rest ih];intros k G rho pre nd dis live fn has body.
 - exact(body k G rho live fn has).
 - inversion nd as [|? ? fresh distinct];subst.
   cbn [branches fold_right scoped map Arrows].
   assert(ty:Typed G(point_type q rho j)(𝓤 3)) by(eapply arrow_application;[exact fn|apply RelationTables.point_typed_in_context]).
   apply(tLam ty).
   change (Typed (G & point_type q rho j)(scoped(under(16+j)rho)(branches rest q t))
     (shift(Arrows(map(point_type q rho)rest)(conclusion rho F)))).
   rewrite shift_arrows,map_map;erewrite (map_ext _ _ (fun i=>points_shift rho q (16+j)i ltac:(lia))).
   unfold conclusion at 1;change (shift(app(rho 14)(F k rho))) with (rename fsucc(app(rho 14)(F k rho))).
   rewrite rename_application;change (rename fsucc(F k rho))with(shift(F k rho));rewrite <-(natural k rho (16+j)) by lia.
   apply(ih _ _ (under(16+j)rho)(j::pre));[exact distinct| |apply around;[lia|assumption]|apply function_next;[lia|assumption]|apply add_point;[apply dis;now left|assumption]|].
   + intros i it [eq|pr];[subst;contradiction|apply(dis i (or_intror it));assumption].
   + intros m D eta wl ff full;apply body;try assumption;intros i it;apply full.
     apply in_app_iff in it as [[eq|mem]|old];apply in_app_iff;[right;now left|now left|right;now right].
Qed.
Definition membership q t:=lambda 14(arrow(carrier q)(closed(𝓤 3)))(branches(indices q) q t).
Lemma install q F t todo k(G:Ctx nat k)rho : 0<q ->stable F ->wires G q rho todo->
 Typed G(F k rho)(selector_type q)->
 (forall m (D:Ctx nat m) eta,wires D q eta todo->function_at D q eta->
 provides D q eta(indices q)->Typed D(scoped eta t)(conclusion eta F))->
 Typed G(scoped rho(membership q t))(app(lift_closed(predicate q))(F k rho)).
Proof.
 intros pos natural live typed body.
 eapply tConv;[|apply predicate_application;assumption|symmetry;apply predicate_beta].
 cbn [membership scoped carrier];unfold lift_closed at 1;rewrite rename_selector_type.
 assert(domain:Typed G(Arrow(selector_type q)(𝓤 3))(𝓤 2)).
 { apply(arrow_formation _ _ _ 1 0);[destruct q;[lia|apply selector_type_formation]|apply tU]. }
 apply(tLam domain);unfold points;rewrite map_map.
 set(eta:=under 14 rho).
 change (Typed (G & Arrow(selector_type q)(𝓤 3))(scoped eta(branches(indices q)q t))
  (Arrows(map(fun j=>app V0(shift(lift_closed(point q j))))(indices q))(app V0(shift(F k rho))))).
 rewrite <-(natural k rho 14) by lia.
 assert(same:forall j,app V0 (shift(lift_closed(point q j)))=point_type q eta j)
 by(intro;unfold point_type;rewrite <-lift_closed_shift;reflexivity).
 rewrite(map_ext _ _ same);apply(branch_lams _ F _ todo []);[assumption|apply seq_NoDup|intros i _ []|apply around;[lia|assumption]| |intros i []|].
 - unfold function_at;pose proof(tV (G & Arrow(selector_type q)(𝓤 3)) fzero)as v.
   change (Typed (G & Arrow(selector_type q)(𝓤 3)) V0(shift(Arrow(selector_type q)(𝓤 3)))) in v.
   rewrite shift_arrow in v;unfold shift in v;rewrite rename_selector_type in v;exact v.
 - intros;apply body;try assumption;now rewrite app_nil_r in *.
Qed.

Definition image q op todo : term_family :=fun k rho=>scoped rho(interpret q op(map name todo)).
Lemma image_stable q op todo : (forall i,In i todo->i<4)->stable(image q op todo).
Proof. intros range k rho id safe;symmetry;unfold image,shift;rewrite rename_as_replace;apply poly_sub.
 unfold evaluation;rewrite !map_map;apply map_ext_in;intros i it;cbn [scoped];unfold under.
 assert(d:(i=?id)=false) by(apply Nat.eqb_neq;pose proof(range _ it);lia).
 rewrite d;exact(eq_sym(rename_as_replace _ _)).
Qed.
Definition signature c ar op:=let q:=S c in let ids:=indices ar in
GroundDegreeHorn.telescope q ids (fun _=>Bottom)(call(data q 5)(interpret q op(map name ids))).
Theorem admission_typed c ar op:ar<=4->referenced op ar->
 Typed ε(finish(admission(S c)ar op))(signature c ar op).
Proof.
 intros arity ref;unfold finish,admission,guard_lams,signature;apply(abstract _ _ _ _ _ _ []);[lia|intros i []|apply seq_NoDup| |].
 - intros j h;unfold indices in h;apply in_seq in h;split;[lia|tauto].
 - intros k G rho live;rewrite app_nil_r in live.
   eapply(install _ (image(S c)op(indices ar)) _ (indices ar));[lia| |exact live| |].
   + apply image_stable;intros i h;exact(proj1(live _ h)).
   + apply GroundDegreePointTyping.formed;[unfold indices;now rewrite length_map,length_seq|].
     intros x [i [<- it]]%in_map_iff;exact(proj1(proj2(live _ it))).
   + intros;apply(GroundDegreeAdmission.enumerate c op (indices ar) []);try assumption.
     * unfold indices;rewrite length_seq;exact ref.
     * constructor.
Qed.
Lemma choose_typed q i : i<q -> Typed ε(finish(choose_point q i))(app(predicate q)(point q i)).
Proof. intro inside.
 rewrite <-(lift_closed_zero(predicate q)),<-(lift_closed_zero(point q i)).
 change (Typed ε(scoped(fun _=>Bottom)(membership q(name(16+i))))(app(lift_closed(predicate q))(lift_closed(point q i)))).
 apply(install _ (fun k _=>@lift_closed k(point q i)) _ []);[lia| |intros j []|apply RelationTables.point_typed_in_context|].
 - intros k rho h ne;unfold shift;now rewrite rename_lift_closed.
 - intros k G rho wires fn ctx;apply ctx;unfold indices;apply in_seq;lia.
Qed.
Definition admissions q := [choose_point q 0;admission q 1 (next(arg 0));
 admission q 2(plus(arg 0)(arg 1));admission q 2(times(arg 0)(arg 1))].
Definition annotations q :=[app(predicate q)(point q 0);step_type q;
 FiniteBinaryDomain.application_type q (BinaryTables.capped_addition q);
 FiniteBinaryDomain.application_type q (BinaryTables.capped_multiplication q)].
Lemma layouts c :
 [signature c 1(next(arg 0));signature c 2(plus(arg 0)(arg 1));signature c 2(times(arg 0)(arg 1))]
 =tl(annotations(S c)).
Proof. cbv beta iota zeta delta [annotations tl signature];repeat f_equal;
 cbv beta iota zeta delta [GroundDegreeHorn.telescope pair_env under predicate_at want interpret
     indices seq fold_left spine nth scoped data FiniteData.data_arguments Nat.eqb Nat.add map
     step_type FiniteBinaryDomain.application_type];unfold Arrow,shift;
 repeat first [rewrite rename_product|rewrite rename_application|rewrite rename_lift_closed|rewrite rename_selector_type];reflexivity.
Qed.
Theorem rows c : Forall2 (Typed ε)(map finish(admissions(S c)))(annotations(S c)).
Proof.
 constructor;[apply choose_typed;lia|]. match goal with |-Forall2 ?rel ?xs _=>change (Forall2 rel xs(tl(annotations(S c)))) end;rewrite <-layouts.
 repeat (constructor;[apply admission_typed;cbn [referenced];lia|]);constructor.
Qed.
Print Assumptions rows.
