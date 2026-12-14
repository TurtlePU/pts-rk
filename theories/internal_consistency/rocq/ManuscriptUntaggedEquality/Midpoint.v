(** Construct a common erased middle term from the scope in the original
    transitivity clause. Both halves of the signed proof see the same site. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import LogicalCases Family.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptSourceCoherence Require UntaggedTotal UntaggedRows UntaggedView SubstituteState.
From ManuscriptUntaggedErasure Require Erasure Window.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition sites Q Tag W R S H i:=nth i[UntaggedRows.width Q;Tag;W;R;S;H]Zero.
Definition fee Q:=Window.width Q(UntaggedRows.width Q).
Lemma fee_ren Q f:rn f(fee Q)=fee(rn f Q).
Proof. unfold fee.
 rewrite <-(ArithmeticSubstitutionComposition.term_variables (Window.width Q(UntaggedRows.width Q)) f),
 Window.width_sub,UntaggedRows.width_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Theorem choose G Q O Tag W R S H n x Z (old:derives G(model Q O(Succ Q)))
 (F:derives G(tables(sites Q Tag W R S H)))(rw:derives G(Le(fee Q)W))(sw:derives G(Le(fee Q)S))
 (sc:derives G(fact O(Succ Q)Scope[n;x]))
 (use:forall J f v a,mv G J f->derives J(site(act f(sites Q Tag W R S H))(rn f n)(rn f x)v a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(tag:=and_left _ _ _ F);pose(raw:=and_left _ _ _ (and_right _ _ _ F));pose(six:=and_right _ _ _ (and_right _ _ _ F)).
 eapply(UntaggedRows.view _ _ _ _ _ (UntaggedTotal.from_scope G Q O Tag n x old tag sc));intros I f m v T.
 pose proof(m _ old)as oc;rewrite model_rename in oc.
 pose proof(m _ F)as M;rewrite tables_ren in M.
 pose proof(m _ sc)as s;rewrite fact_rename in s.
 pose proof(m _ rw)as p;pose proof(m _ sw)as q;cbn[rename_formula]in p,q;rewrite fee_ren in p,q.
 pose proof(and_left _ _ _ M)as tags;pose(rc:=and_left _ _ _ (and_right _ _ _ M));pose(sx:=and_right _ _ _ (and_right _ _ _ M)).
 pose proof(and_left _ _ _ T)as h.
 assert(tg:derives I(Untagged.table(UntaggedRows.width(rn f Q))(rn f Tag))).
 { change(derives I(Untagged.table(rn f(UntaggedRows.width Q))(rn f Tag)))in tags.
   rewrite SubstituteState.width_ren in tags;exact tags. }
 pose(E:=Erasure.from_rows I(rn f Q)(rn f O)_ (rn f Tag)(rn f W)(rn f R)(rn f S)(rn f H)(rn f n)(rn f x)v oc tg rc sx p q s h).
 eapply(Window.open_result _ _ _ _ _ _ E);intros J g m' w B.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (rn g v)w).
 - intros A D;pose proof(m' _ (m _ D))as d;rewrite ArithmeticDomainSyntax.rename_formula_comp in d;exact d.
 - unfold site;apply and_intro.
   + pose proof(m' _ h)as t;rewrite UntaggedView.row_ren in t;unfold sites,act;cbn[nth].
     rewrite <-SubstituteState.width_ren, !rename_term_comp in t;exact t.
   + apply and_intro;[pose proof(and_left _ _ _ B)as row|pose proof(and_left _ _ _ (and_right _ _ _ B))as row];
     unfold Window.code,Erasure.job,act,sites in row|-*;cbn[nth]in row|-*;rewrite !rename_term_comp in row;exact row.
Qed.
Print Assumptions choose.
Theorem transitive_family G Q O Tag W R S H V K R1 m1 n x mid y B
 (e:=sites Q Tag W R S H)
 (old:derives G(model Q O(Succ Q)))(F:derives G(tables e))(rw:derives G(Le(fee Q)W))(sw:derives G(Le(fee Q)S))
 (original_middle:derives G(fact O(Succ Q)Scope[n;mid]))
 (dst:derives G(TypingProgram.model V R1 m1 K))(wide:derives G(Le S B))(space:derives G(Le(Workspace.price B)V))
 (one:derives G(family e V K B n x mid))(two:derives G(family e V K B n mid y)):
 derives G(family e V K(Workspace.price B)n x y).
Proof.
 eapply(choose G Q O Tag W R S H n mid _ old F rw sw original_middle);intros I f h a m M.
 rewrite family_ren,LogicalCases.fee_ren. apply Family.introduce;intros J g v b w c u L Y.
 pose(push:=fun Z (d:derives G Z)=>u _ (m _ d)).
 pose proof(u _ M)as middle;rewrite site_ren in middle.
 pose proof(push _ one)as l;pose proof(push _ two)as r;rewrite !family_ren in l,r.
 pose proof(push _ dst)as row;rewrite !TypingViews.model_ren in row.
 pose proof(push _ space)as fit;cbn[rename_formula]in fit;rewrite !LogicalCases.fee_ren in fit.
 rewrite LogicalCases.fee_ren.
 exact(LogicalCases.at_middle J _ _ _ _ _ _ _ _ _ _ v b (rn g h)(rn g a) w c row (push _ wide) fit l r L middle Y).
Qed.
Print Assumptions transitive_family.
