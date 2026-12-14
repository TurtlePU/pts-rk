(** Dependent finite enumeration over the literal selector and guard wires.
    The padding binder uses name 9, distinct from all four inputs and guards. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive
 DirectRFiniteTables DirectRFiniteObservations DirectRFiniteLawElimination DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationLaws
 GroundDegreeObservationSize GroundDegreePointTyping GroundDegreeMotive GroundDegreeSelector.
Import ListNotations Codes Core Structural NegativeLogic Positive FiniteTables
 FiniteObservations FiniteLawElimination.
Unset Implicit Arguments.

Definition under {k} i (rho:nat->Term nat k) j := if j=?i then V0 else shift(rho j).
Definition args q pre tail := map(at_point q)pre ++ tail.
Definition goal_at {k} (rho:nat->Term nat k) q H pre tail := scoped rho(body q H(args q pre tail)).
Definition wires {k} (G:Ctx nat k) q rho todo := forall i, In i todo ->
 i<4 /\ Typed G (rho i)(selector_type q) /\ Typed G(rho(4+i))(delta q(rho i)).
Lemma around {k} (G:Ctx nat k) q rho todo B h : 8<=h -> wires G q rho todo ->
 wires (G & B) q (under h rho) todo.
Proof.
 intros safe inp i inside;destruct(inp i inside)as [small [t d]].
 assert(E:i=?h=false) by(apply Nat.eqb_neq;lia).
 assert(F:4+i=?h=false) by(apply Nat.eqb_neq;lia). unfold under;rewrite E,F.
 split;[assumption|split].
 - pose proof(weakening RankSorts _ _ B t)as got;unfold shift in got;now rewrite rename_selector_type in got.
 - pose proof(weakening RankSorts _ _ B d)as got;unfold shift in got;now rewrite rename_delta in got.
Qed.
Lemma select_formed {k} (G:Ctx nat k) q H rho pre tail : In H laws ->
 length pre+length tail=arity H -> (forall t,In t tail->Typed G(scoped rho t)(selector_type q))->
 Typed G(goal_at rho q H pre tail)(𝓤(level(hypotheses H))).
Proof.
 intros member ar ty;destruct(scope _ member) as [last hyps].
 unfold goal_at,body;apply telescope_formed.
 - intros t [point|other]%in_app_iff;[apply in_map_iff in point as [i [<- _]];apply RelationTables.point_typed_in_context|now apply ty].
 - unfold args;now rewrite length_app,length_map,ar.
 - unfold args;now rewrite length_app,length_map,ar.
Qed.
Definition motive_at q H pre todo :=
 lambda 8 (carrier q)(padded(body q H(args q pre(name 8::map name todo)))).
Lemma opened {k} q H pre todo (rho:nat->Term nat k) u :
 (forall i,In i todo->i<4) ->
 let Q:=scoped rho(motive_at q H pre todo) in
 forall arg,scoped rho arg=u->
 app Q u =ᵝ Arrow(lift_closed J2)(goal_at rho q H pre(arg::map name todo)).
Proof.
 intros range Q arg <-;unfold Q,motive_at,padded;cbn [scoped];eapply beta_trans;[apply beta_contract|].
 rewrite subst_arrow,subst_closed;match goal with |- ?a =ᵝ ?b=>enough (E:a=b) by (rewrite E;apply beta_refl) end;f_equal;unfold goal_at,subst;apply body_sub.
 unfold evaluation,args;rewrite !map_app,!map_map;cbn [map scoped];f_equal.
 - apply map_ext;intro;apply replace_lift_closed.
 - f_equal;apply map_ext_in;intros t it;apply in_map_iff in it as [i [<- hi]];cbn [scoped];assert(e8:(i=?8)=false) by(apply Nat.eqb_neq;pose proof(range _ hi);lia).
   rewrite e8;apply replace_shift_substitution.
Qed.
Lemma pad_type {k} (G:Ctx nat k) t r : Typed G t (𝓤 r) -> r<=3 ->
 Typed G (Arrow(lift_closed J2)t)(𝓤 3).
Proof. intros ty small;pose proof(arrow_formation G _ _ 2 r (lift_closed_typed G _ _ J2_formation)ty) as got.
 replace (Nat.max 3 r) with 3 in got by lia;exact got. Qed.
Lemma motive_formed {k} (G:Ctx nat k) c H rho pre todo:
 In H laws ->length pre+S(length todo)=arity H -> wires G (S c) rho todo ->
 Typed G(scoped rho(motive_at(S c)H pre todo))(Arrow(selector_type(S c))(𝓤 3)).
Proof.
 intros law ar ws;unfold motive_at,carrier;cbn [scoped].
 change (@lift_closed k (@selector_type(S c)0)) with (rename (@empty_renaming k)(@selector_type(S c)0)).
 rewrite rename_selector_type;apply(tLam(selector_type_formation (S c) G)).
 unfold padded;cbn [scoped].
 eapply (pad_type _ _ (level(hypotheses H)));[|unfold level;destruct(hypotheses H);lia].
 apply select_formed;[assumption|cbn [length];now rewrite length_map|].
 intros t [<-|inside];[cbn [scoped];pose proof(tV(G & selector_type(S c)) fzero)as v;change (Typed (G & selector_type(S c)) V0 (rename fsucc (selector_type(S c)))) in v;rewrite rename_selector_type in v;exact v|].
 apply in_map_iff in inside as [i [<- it]];exact(proj1(proj2(around G (S c) rho todo (selector_type(S c)) 8 ltac:(lia) ws i it))).
Qed.

Lemma apply_branches {k} (G:Ctx nat k) q u h Q ks:
 Typed G h(delta q u) -> Typed G Q(Arrow(selector_type q)(𝓤 3))->
 Forall2(fun x t=>Typed G t(app Q x))(points q)ks ->
 Typed G(table_apply(app h Q)ks)(app Q u).
Proof.
 intros wh wq rows;pose proof(tApp wh wq)as w.
 change (Typed G(app h Q)(subst (Arrows(map(fun x=>app V0(shift x))(points q))
   (app V0(shift u)))Q)) in w.
 unfold subst in w;rewrite replace_arrows,map_map in w.
 assert(sub: forall x:Term nat k,subst(app V0(shift x))Q=app Q x).
 { intro x;rewrite subst_app,subst_V0,substitute_shift;reflexivity. }
 change (Typed G(app h Q)(Arrows(map(fun x=>subst(app V0(shift x))Q)(points q))
   (subst(app V0(shift u))Q))) in w.
 rewrite sub,(map_ext _ _ sub) in w.
 revert w;generalize (app h Q);induction rows;intros f wf;[exact wf|].
 apply IHrows;exact(arrow_application _ _ _ _ _ wf H).
Qed.
Lemma raised_goal {k} (rho:nat->Term nat k) q H pre j todo:
 (forall i,In i todo->i<4) ->
 shift(goal_at rho q H pre(at_point q j::map name todo))=
 goal_at (under 9 rho) q H (pre++[j]) (map name todo).
Proof.
 intro range;unfold shift,goal_at;apply body_ren;unfold evaluation,args;
 rewrite (map_app (at_point q) pre [j]),<- app_assoc;cbn [map List.app];rewrite !map_app,!map_map;cbn [map].
 f_equal;[apply map_ext;intro;apply rename_lift_closed|].
 f_equal;[apply rename_lift_closed|]. apply map_ext_in;intros t it;apply in_map_iff in it as [i [<- hi]];cbn [scoped];unfold under.
 assert(e9:(i=?9)=false) by(apply Nat.eqb_neq;pose proof(range _ hi);lia);now rewrite e9.
Qed.
Lemma map_pairs {A B C} (P:B->C->Prop) (xs:list A) f g :
 (forall x,In x xs -> P(f x)(g x))->Forall2 P(map f xs)(map g xs).
Proof. induction xs;intro ok;constructor;[apply ok;now left|apply IHxs;intros;apply ok;now right]. Qed.
Lemma identity_at {k} (G:Ctx nat k) rho : Typed G(scoped rho unit2)(lift_closed J2).
Proof.
 unfold unit2;cbn [scoped]. change (@lift_closed k J2) with (rename (@empty_renaming k) (Arrow Top Top));rewrite rename_arrow.
 apply(tLam (lift_closed_typed G _ _ top_formation));exact(tV _ fzero).
Qed.

Theorem enumerate c H todo : In H laws ->forall pre k (G:Ctx nat k) rho,
 length pre+length todo=arity H -> Forall(fun j=>j<=c)pre ->wires G(S c)rho todo ->
 Typed G(scoped rho(split(S c)todo pre(body(S c)H)(point_leaf c H)))
  (goal_at rho (S c) H pre(map name todo)).
Proof.
 intro law;induction todo as [|i rest ih];intros pre k G rho ar nums inputs.
 - unfold goal_at,args;cbn [map];rewrite app_nil_r;apply live_point;[assumption|cbn [length] in ar;lia|assumption].
 - assert(ws:wires G(S c)rho rest) by(intros j it;apply inputs;now right).
   assert(range:forall j,In j rest->j<4) by(intros j it;exact(proj1(ws j it))).
   destruct(inputs i (or_introl eq_refl))as [ix [ti di]].
   set(Q:=scoped rho(motive_at(S c)H pre rest)).
   assert(wq:Typed G Q(Arrow(selector_type(S c))(𝓤 3))) by(apply motive_formed;assumption).
   set(bs:=map(fun j=>lambda 9 (closed J2)(split(S c)rest(pre++[j])(body(S c)H)(point_leaf c H)))(indices(S c))).
   assert(branches:Forall2(fun x t=>Typed G t(app Q x))(points(S c))(map(scoped rho)bs)).
   { unfold points,bs,indices;rewrite map_map;apply map_pairs;intros j hit;apply in_seq in hit.
     eapply tConv;[|exact(arrow_application _ _ _ _ _ wq (RelationTables.point_typed_in_context G (S c)j))|].
     2:{ symmetry;exact(opened _ H pre rest rho _ range (at_point(S c)j) eq_refl). }
     cbn [scoped];apply(tLam(lift_closed_typed G _ _ J2_formation)).
     change (Typed (G & lift_closed J2) (scoped (under 9 rho)(split(S c)rest(pre++[j])(body(S c)H)(point_leaf c H)))
       (shift(goal_at rho (S c) H pre(at_point(S c)j::map name rest)))).
     rewrite raised_goal by assumption;apply ih.
     - rewrite length_app;cbn [length] in *;lia.
     - apply Forall_app;split;[assumption|constructor;[lia|constructor]].
     - apply around;[lia|assumption]. }
   pose proof(apply_branches G (S c) _ _ Q _ di wq branches) as family.
   cbn [split];change (Typed G (app (scoped rho(spine bs(call(name(4+i))(motive_at(S c)H pre rest))))(scoped rho unit2))
                       (goal_at rho (S c) H pre(name i::map name rest))).
   rewrite scoped_spine;eapply (arrow_application _ _ _ (lift_closed J2));[|apply identity_at].
   eapply tConv;[exact family| |exact(opened _ H pre rest rho _ range (name i) eq_refl)].
   eapply pad_type;[eapply select_formed;[exact law|cbn [length] in *;now rewrite length_map|]|unfold level;destruct(hypotheses H);lia].
   intros t [<-|inside];[exact ti|apply in_map_iff in inside as [j [<- it]];exact(proj1(proj2(ws j it)))].
Qed.
Print Assumptions enumerate.
