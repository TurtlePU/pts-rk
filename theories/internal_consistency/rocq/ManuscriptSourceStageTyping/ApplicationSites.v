(** Eliminate the two bounded witnesses of each of the three selected sites
    into a common deduction context, retaining the original site tables. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require ScopedSorts.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Lemma three G e n u s t Z
 (arg : derives G (ScopedSorts.choice e n u))
 (left : derives G (ScopedSorts.choice e (Succ n) s))
 (right : derives G (ScopedSorts.choice e (Succ n) t))
 (use : forall J f v w h a j d, mv G J f ->
   derives J (Sites.site (act f e) (rn f n) (rn f u) v w) ->
   derives J (Sites.site (act f e) (Succ (rn f n)) (rn f s) h a) ->
   derives J (Sites.site (act f e) (Succ (rn f n)) (rn f t) j d) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ScopedSorts.take; [exact arg|]. intros I f v w m A.
 pose proof (m _ left) as B; rewrite ScopedSorts.moved in B.
 eapply ScopedSorts.take; [exact B|]. intros J g h a l B'.
 pose proof (l _ (m _ right)) as C; rewrite ArithmeticDomainSyntax.rename_formula_comp,ScopedSorts.moved in C.
 eapply ScopedSorts.take; [exact C|]. intros K k j d o C'.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use K (fun i=>k(g(f i))) (rn k(rn g v)) (rn k(rn g w)) (rn k h) (rn k a) j d).
 - intros F D; pose proof (o _ (l _ (m _ D))) as P; rewrite !ArithmeticDomainSyntax.rename_formula_comp in P; exact P.
 - pose proof (o _ (l _ A)) as P; rewrite !Sites.site_ren in P.
   unfold Sites.site,act in P|-*; repeat rewrite rename_term_comp in P;repeat rewrite rename_term_comp; exact P.
 - pose proof (o _ B') as P; rewrite Sites.site_ren in P.
   unfold Sites.site,act in P|-*; cbn[rename_term] in P; repeat rewrite rename_term_comp in P; exact P.
 - unfold Sites.site,act in C'|-*; cbn[rename_term] in C'; repeat rewrite rename_term_comp in C'; exact C'.
Qed.
Print Assumptions three.
