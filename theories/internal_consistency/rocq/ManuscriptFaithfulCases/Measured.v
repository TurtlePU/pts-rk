(** The same lookup inversion carries a formation at the independently chosen trace site. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticTyping Require HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row Q R op xs:=(fact R(Succ Q)op xs).
Local Abbreviation ext:=(binary GExtend).
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptFaithfulDispatch Require Introduce Split.
From ManuscriptFaithfulMeasured Require Contract.

Definition paid (t:env) tags dn C A (p:env):=
 And(Split.formed(t 0)(t 1)tags dn C A p)(And(Depth.tree(t 18)(t 19)(p 3)(p 7))(Le(p 7)(t 8))).

Lemma chosen G t tags dn C A p (receipt:derives G(paid t tags dn C A p)):
 FormationChoice.selected G t tags dn(ext C A)(p 1)(p 4)(p 6).
Proof.
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ (p 3)(p 2)(p 5)(p 7)
  (and_left _ _ _ receipt)(and_left _ _ _(and_right _ _ _ receipt))(and_right _ _ _(and_right _ _ _ receipt))).
Qed.

Lemma moved t tags dn C A p f:rename_formula f(paid t tags dn C A p)=
 paid(act f t)(rn f tags)(rn f dn)(rn f C)(rn f A)(act f p).
Proof. unfold paid,Depth.tree,Depth.row;cbn [rename_formula];rewrite Split.formed_ren,fact_rename;reflexivity. Qed.

Definition leaf G t tags q R W P V K dn C A D E:=forall J f,mv G J f->forall p,
 derives J(paid(act f t)(rn f tags)(rn f dn)(rn f C)(rn f A)p)->
 Split.newest J(rn f q)(rn f R)(rn f C)(rn f A)(p 0)(p 1)->
 derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)Zero(p 4)(p 6)).
Definition step G t tags q R W P V K dn C A D E:=forall J f,mv G J f->forall p k X,
 derives J(paid(act f t)(rn f tags)(rn f dn)(rn f C)(rn f A)p)->
 Split.predecessor J(rn f q)(rn f R)(rn f C)(rn f A)(p 0)(p 1)k X->
 derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(Succ k)(p 4)(p 6)).

Theorem extend G t tags q R W P V K dn C A D E(raw:derives G(model q R(Succ q)))
 (zero:leaf G t tags q R W P V K dn C A D E)(succ:step G t tags q R W P V K dn C A D E):
 derives G(Contract.context t tags q R W P V K dn(ext C A)D E).
Proof.
 apply Contract.put;intros J f mf p offered.
 pose proof(and_left _ _ _ offered)as h;pose proof(and_right _ _ _ offered)as keep.
 change(derives J(row(rn f q)(rn f R)Lookup[rn f(ext C A);p 0;p 1]))in h.
 change(derives J(And(Faithful.formed(rn f(t 0))(rn f(t 1))(rn f tags)(rn f dn)(rn f(ext C A))
 (p 1)(p 2)(p 3)(p 4)(p 5)(p 6))(And(Depth.tree(rn f(t 18))(rn f(t 19))(p 3)(p 7))(Le(p 7)(rn f(t 8))))))in keep.
 rewrite ArithmeticBinaryConstructors.binary_rename in h,keep.
 change(derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(p 0)(p 4)(p 6))).
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 eapply(Split.lookup J(rn f q)(rn f R)(rn f C)(rn f A)(p 0)(p 1)(paid(act f t)(rn f tags)(rn f dn)(rn f C)(rn f A)p)_ src h keep).
 - intros I g mg data branch;rewrite moved in data;rewrite Introduce.output_ren.
   unfold paid,act in data;cbv beta in data;repeat rewrite ArithmeticEquality.rename_term_comp in data.
   repeat rewrite ArithmeticEquality.rename_term_comp in branch;repeat rewrite ArithmeticEquality.rename_term_comp.
   eapply Introduce.same_index;[exact(ArithmeticEquality.symmetry _ _ _ (fst(fst branch)))|].
   eapply(zero I (fun i=>g(f i)) _ (act g p)data branch).
   Unshelve. intros L proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply mg,mf,proof.
 - intros I g mg k X data branch;rewrite moved in data;rewrite Introduce.output_ren.
   unfold paid,act in data;cbv beta in data;repeat rewrite ArithmeticEquality.rename_term_comp in data.
   repeat rewrite ArithmeticEquality.rename_term_comp in branch;repeat rewrite ArithmeticEquality.rename_term_comp.
   eapply Introduce.same_index;[exact(ArithmeticEquality.symmetry _ _ _ (fst(fst(fst(fst(fst branch))))))|].
   eapply(succ I (fun i=>g(f i)) _ (act g p)k X data branch).
   Unshelve. intros L proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply mg,mf,proof.
Qed.
Print Assumptions extend.
