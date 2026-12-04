(** Endpoint erasures fit the table that contains their two Code rows.
    The independent, smaller budget applies to the signed proof. *)
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Definition matrix (a:env) :=
 And(erases(a 2)(a 3)(a 5)(a 6)(a 0))
 (And(erases(a 2)(a 3)(a 5)(a 7)(a 1))(Sites.answer(a 2)(a 3)(a 4)(a 5)(a 0)(a 1))).
Definition packet V H bound n T Y :=
 locals 2 V (matrix Var) [V;H;bound;n;T;Y] (fun _=>Zero).
Lemma matrix_sub a f : subst_formula f(matrix a)=matrix(mapped(subst_term f)a).
Proof. unfold matrix,erases;cbn [subst_formula];rewrite !fact_subst,Sites.answer_sub;reflexivity. Qed.
Lemma packet_ren V H bound n T Y f : rename_formula f(packet V H bound n T Y)=
 packet(rn f V)(rn f H)(rn f bound)(rn f n)(rn f T)(rn f Y).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma put G V H bound n T Y x y
 (l:derives G(erases V H n T x))(r:derives G(erases V H n Y y))(p:derives G(Sites.answer V H bound n x y)):
 derives G(packet V H bound n T Y).
Proof.
 apply(introduce G 2 V (matrix Var) [V;H;bound;n;T;Y] (fun _=>Zero) (fields[x;y](fun _=>Zero))).
 - intros [|[|i]] hi;cbn [fields];try lia;first[exact(Workspace.field _ _ _ _ _ 2 l)|exact(Workspace.field _ _ _ _ _ 2 r)].
 - unfold RoundLogic.call;rewrite matrix_sub;exact(and_intro _ _ _ l(and_intro _ _ _ r p)).
Qed.
Lemma take G V H bound n T Y Z (found:derives G(packet V H bound n T Y))
 (use:forall J f, moves G J f->forall x y e,
 derives J(Le e(rn f bound))->derives J(erases(rn f V)(rn f H)(rn f n)(rn f T)x)->
 derives J(erases(rn f V)(rn f H)(rn f n)(rn f Y)y)->
 derives J(SignedRows.row(rn f V)(rn f H)(rn f n)e x y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(eliminate _ 2 _ (matrix Var) _ _ _ found);intros J f m v b row.
 unfold RoundLogic.call in row;rewrite matrix_sub in row.
 assert(l:derives J(erases(rn f V)(rn f H)(rn f n)(rn f T)(v 0)))by exact(and_left _ _ _ row).
 assert(r:derives J(erases(rn f V)(rn f H)(rn f n)(rn f Y)(v 1)))by exact(and_left _ _ _(and_right _ _ _ row)).
 eapply(Sites.take J (rn f V)(rn f H)(rn f bound)(rn f n)(v 0)(v 1) _ (and_right _ _ _(and_right _ _ _ row))).
 intros I g e mv price path;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ l)as l';pose proof(mv _ r)as r';rewrite erases_ren in l',r'.
 unfold Sites.signed in path.
 repeat rewrite ArithmeticEquality.rename_term_comp in l'.
 repeat rewrite ArithmeticEquality.rename_term_comp in r'.
 repeat rewrite ArithmeticEquality.rename_term_comp in path.
 rewrite ArithmeticEquality.rename_term_comp in price.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) _ _ e price l' r' path).
Qed.
