From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Moves.
Import ListNotations FirstOrder FunctionalSyntax.

Record world := W { dim:nat; ctx:list(formula dim); bank:nat->term dim }.
Definition proves w := @derives (dim w)(ctx w).
Record move (w j:world) := M {
 ren:Fin(dim w)->Fin(dim j);
 incl:Moves.include (ctx w)(ctx j) ren;
 fields:forall i,trename ren (bank w i)=bank j i
}.
Arguments ren {w j} _ _.
Arguments incl {w j} _.
Arguments fields {w j} _ _.
Definition id w : move w w.
Proof. refine {|ren:=fun i=>i|};[intros A ha;now rewrite Moves.form_id by reflexivity|intro;apply Moves.term_id;reflexivity]. Defined.
Definition comp {w j k}(f:move w j)(g:move j k):move w k.
Proof. refine {|ren:=fun i=>ren g(ren f i)|}.
 - intros A ha;rewrite <-(Moves.form_comp A _ _ (ren f)(ren g) _) by reflexivity;apply(incl g),(incl f),ha.
 - intro i;rewrite <-(Moves.term_comp _ (ren f)(ren g) _) by reflexivity;now rewrite !fields.
Defined.
Definition push w A := W (dim w)(A::ctx w)(bank w).
Definition wk w A : move w(push w A).
Proof. refine (M w (push w A) (fun i=>i) _ _);[intros B h;right;now rewrite Moves.form_id by reflexivity|intro;apply Moves.term_id;reflexivity]. Defined.
Definition up w := W (S(dim w))(map(frename fsucc)(ctx w))(fun i=>trename fsucc(bank w i)).
Definition lift w : move w(up w).
Proof. refine (M w (up w) fsucc _ _);[intros A ha;now apply in_map|reflexivity]. Defined.
Definition transport {w j}(f:move w j) A (h:proves w A):proves j(frename(ren f)A) :=
 Moves.proof _ _ h _ _ _ (incl f).
Definition extend w A := push(up w)A.
Definition enter w A : move w(extend w A).
Proof. refine (M w (extend w A) fsucc _ _);[intros B h;right;now apply in_map|reflexivity]. Defined.
Definition sq {w j k}(f:move w j)(g:move j k)t :
 trename(ren g)(trename(ren f)t)=trename(ren(comp f g))t :=
 Moves.term_comp t (ren f)(ren g)(ren(comp f g))(fun _=>eq_refl).
Definition fq {w j k}(f:move w j)(g:move j k)A :
 frename(ren g)(frename(ren f)A)=frename(ren(comp f g))A :=
 Moves.form_comp A _ _ (ren f)(ren g)(ren(comp f g))(fun _=>eq_refl).
Definition literal w A := fm(bank w)A.
Lemma keep {w j} (f:move w j) A : proves w(literal w A)->proves j(literal j A).
Proof. intro h;pose proof(transport f _ h) as t;unfold literal in *;erewrite Cut.template_ren in t;[exact t|apply fields]. Qed.
Lemma ex_open w (e:nat->term(dim w)) i p Z
 (some:proves w(fm e(Ex i p)))
 (use:forall j(f:move w j)(t:term(dim j)),proves j(fm(set(fun a=>trename(ren f)(e a))i t)p)->proves j(frename(ren f)Z)):
 proves w Z.
Proof. eapply existential_elim;[exact some|].
 exact(use _ (enter w(fm(Language.up e i)p))(variable fzero)(here_rule _ _)).
Qed.
