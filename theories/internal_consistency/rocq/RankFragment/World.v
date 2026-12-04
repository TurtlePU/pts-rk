(** Select one model parameter for an entire finite family and carry it,
    unchanged, through the source proof and its eigenvariables. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Hw Require Syntax Theories.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From GenRule Require Rule.
From UniformLogic Require Branch.
From RankFragment Require Import Reading Reference Binder Choice.
From RankFragment Require SliceBinder Limited Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'zv'":=(variable fzero).
Definition shift {n m}(f:Fin n->Fin m)(u:option(name n)):=option_map(map_pair(trename f))u.
Lemma gap_ren {n m} ps(f:Fin n->Fin m)a:frename f(gap ps a)=gap ps(map_pair(trename f)a).
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),gap_sub;
 unfold map_pair;now rewrite !(Rule.variable_terms f _ (fun _=>eq_refl)). Qed.
Lemma chosen_ren {n m} ps(f:Fin n->Fin m)u:frename f(admissible ps u)=admissible ps(shift f u).
Proof. destruct u;[apply gap_ren|unfold admissible,neg;cbn [frename];now rewrite missing_ren]. Qed.
Lemma has_ren {n m} ps(f:Fin n->Fin m)u a:frename f(has_name ps u a)=has_name ps(shift f u)(map_pair(trename f)a).
Proof. destruct u;rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j))));
 cbn [has_name shift option_map];[rewrite SliceBinder.inside_sub|rewrite name_sub];
 unfold map_pair;cbn [fst snd];now rewrite !(Rule.variable_terms f _ (fun _=>eq_refl)). Qed.
Lemma read_ren {n m} ps(f:Fin n->Fin m)u v p:frename f(read ps u v p)=read ps(shift f u)(move f v)p.
Proof. destruct u;[apply SliceBinder.ren|apply Binder.ren]. Qed.
Lemma introduce {n} ps(u:option(name n))p G v
 (child:forall m J(f:Fin n->Fin m),Moves.include G J f->forall x,derives J(has_name ps(shift f u)x)->
 derives J(read ps(shift f u)(L.push x(move f v))p)):derives G(read ps u v(H.All p)).
Proof. destruct u;[apply SliceBinder.introduce|apply Binder.introduce];exact child. Qed.
Lemma specialize {n} ps(u:option(name n))p G v x:
 derives G(has_name ps u x)->derives G(read ps u v(H.All p))->derives G(read ps u(L.push x v)p).
Proof. destruct u;[apply SliceBinder.specialize|apply Binder.specialize]. Qed.
Theorem select {n} G ps(Z:formula n)
 (use:forall m J(f:Fin n->Fin m),Moves.include G J f->forall model,derives J(admissible ps model)->derives J(frename f Z)):
 derives G Z.
Proof. apply(Branch.cases G(missing ps)).
 - eapply existential_elim;[apply here_rule|].
   eapply existential_elim;[apply here_rule|].
   match goal with |-derives (?M::?J)_=>assert(inc:Moves.include G(M::J)(fun i=>fsucc(fsucc i)))end.
   { intros F H;right;apply in_map_iff;exists(frename fsucc F);split;[apply Moves.form_comp;reflexivity|right;apply in_map;now right]. }
   rewrite(Moves.form_comp Z _ _ fsucc fsucc _ (fun i=>@eq_refl _ (fsucc(fsucc i)))).
   apply(use _ _ _ inc(Some(variable(fsucc fzero),zv))),here_rule.
 - assert(inc:Moves.include G(neg(missing ps)::G)(fun i=>i)).
   { intros F H;right;rewrite Moves.form_id;[exact H|reflexivity]. }
   pose(d:=use _ _ _ inc None(here_rule _ _));rewrite Moves.form_id in d by reflexivity;exact d.
Qed.
Definition law ps p:=forall n G(model:option(name n))v,derives G(Virtual.closed Stopped.law)->
 derives G(admissible ps model)->(forall i,derives G(has_name ps model(v i)))->derives G(read ps model v p).
Lemma gen ps p(l:law ps p):law ps(H.All p).
Proof. intros n G u v cl chosen args;apply introduce;intros m J f inc x nm;apply l.
 - exact(Stabilizer.closed_move _ _ _ _ _ inc cl).
 - rewrite <-chosen_ren;exact(Moves.proof _ _ chosen _ _ _ inc).
 - intros [|i];[exact nm|unfold L.push,move;rewrite <-has_ren;exact(Moves.proof _ _ (args i) _ _ _ inc)].
Qed.
Lemma many ps k p(l:law ps p):law ps(Endpoint.close k p).
Proof. induction k;[exact l|apply gen,IHk]. Qed.
(** Every eligible choice proves the same source sentence in its own
    interpretation. Selection above proves that the parameter domain is inhabited. *)
Definition continuing {n} ps p:formula n:=conjunction
 (implication(admissible ps None)(read ps None(fun _=>(zero,zero))p))
 (universal(universal(implication(admissible ps(Some(variable(fsucc fzero),zv)))
 (read ps(Some(variable(fsucc fzero),zv))(fun _=>(zero,zero))p)))).
Theorem publish ps p (l:law ps p){n} G(cl:@derives n G(Virtual.closed Stopped.law)):derives G(continuing ps p).
Proof. apply conjunction_intro;[apply implication_intro|apply universal_intro,universal_intro,implication_intro].
 - apply l;[apply under;exact cl|apply here_rule|intro;exact(Choice.standard _ ps None 0(under _ _ _ cl)(here_rule _ _))].
 - match goal with |-derives (?N::?J)_=>assert(inc:Moves.include G(N::J)(fun i=>fsucc(fsucc i)))end.
   { intros F H;right;apply in_map_iff;exists(frename fsucc F);split;[apply Moves.form_comp;reflexivity|now apply in_map]. }
   pose(live:=Stabilizer.closed_move _ _ _ _ _ inc cl).
   apply l;[exact live|apply here_rule|intro;exact(Choice.standard _ ps (Some(variable(fsucc fzero),zv)) 0 live(here_rule _ _))].
Qed.
Print Assumptions select.
Print Assumptions gen.
Print Assumptions publish.
