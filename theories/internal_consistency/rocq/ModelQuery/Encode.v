(** Every admitted vector has a physical representative. The old assignment
    chosen for the empty vector contributes no digit to the eventual layout. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Moves.
From ModelQuery Require Import Physical World Syntax Ports Layout Binder.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Definition admitted w (rho:list(term(dim w))) := forall x,In x rho->proves w(cap w 0 x).
Lemma mapped {w j k}(f:move w j)(g:move j k) xs:
 map(trename(ren g))(map(trename(ren f))xs)=map(trename(ren(comp f g)))xs.
Proof. rewrite map_map;apply map_ext;intro;apply sq. Qed.
Theorem run w (rho:list(term(dim w))) Z (c:proves w(literal w certificate))
 (all:admitted w rho)(width:room w(length rho))
 (use:forall j(f:move w j)e,proves j(cap j 1 e)->Syntax.layout j e(map(trename(ren f))rho)->
 proves j(frename(ren f)Z)):proves w Z.
Proof.
 revert Z use;induction rho as [|x tail ih];intros Z use.
 - pose(h:=use w (World.id w) zero (lhs(lhs(basis_of w c))) ltac:(intros i hi;cbn in hi;lia)).
   rewrite Moves.form_id in h by reflexivity;exact h.
 - apply(ih ltac:(intros u hu;apply all;now right) ltac:(intros i hi;apply width;cbn;lia)).
   intros j f e ee lo. pose(xx:=fit_move f _ _ (all x (or_introl eq_refl))).
   apply(child j e(trename(ren f)x) _ (keep f _ c) ee xx).
   intros k g z zz edge;rewrite fq. apply(use k(comp f g)z zz).
   cbn [map];rewrite <-sq,<-mapped.
   apply(raised k _ _ z _ (keep(comp f g)_ c) (fit_move g _ _ ee) (fit_move g _ _ xx) zz edge
       (layout_move g _ _ lo)).
   rewrite !length_map;apply(room_move(comp f g)),width.
Qed.
Print Assumptions run.
