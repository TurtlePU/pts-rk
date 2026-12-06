(** Read the physical substitution on a tagged application, abstraction or
    product and retain the actual rows for its children and binder link. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCallArguments ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors
 ArithmeticSubstitutionNodeView ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticOperationLeaves
 ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticTreeCodes.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Definition inspect G q W R k u a b t Z (M:derives G(model W R(Succ W)))(d:derives G(sub W R k u(binary(tag q)a b)t))
 (go:forall J f x y v,moves G J f->derives J(Eq(rn f t)(binary(tag q)x y))->
 derives J(ArithmeticSubstitutionBinaryConstructors.link q(rn f R)(Succ(rn f W))(rn f u)v)->
 derives J(sub(rn f W)(rn f R)(rn f k)(rn f u)(rn f a)x)->
 derives J(sub(rn f W)(rn f R)(next q(rn f k))v(rn f b)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticSubstitutionNodeView.node_view _ q _ _ _ _ _ _ _ M d)].
 match goal with |-derives (?F::?J) _=>pose(h:=here J F);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W F)end.
 apply(go _ _ (Var 2)(Var 1)(Var 0)m);repeat first[exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in
 first[exact(and_left _ _ _ r)|exact(and_left _ _ _ (and_right _ _ _ r))|exact(and_right _ _ _ (and_right _ _ _ r))]].
Qed.
Definition application G W R k u a b t Z (M:derives G(model W R(Succ W)))(d:derives G(sub W R k u(ap a b)t))
 (go:forall J f x y,moves G J f->derives J(Eq(rn f t)(ap x y))->
 derives J(sub(rn f W)(rn f R)(rn f k)(rn f u)(rn f a)x)->
 derives J(sub(rn f W)(rn f R)(rn f k)(rn f u)(rn f b)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect G AppNode _ _ _ _ _ _ _ _ M d);intros J f x y v mv root link l r.
 apply(go J f x y mv root l);eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|exact(symmetry _ _ _ link)|apply eq_reflexivity|apply eq_reflexivity|exact r].
Qed.
Lemma two_sorts G W R k u a b t (M:derives G(model W R(Succ W)))(d:derives G(sub W R k u(ap(sort a)(sort b))t)):
 derives G(Eq t(ap(sort a)(sort b))).
Proof.
 eapply(application _ _ _ _ _ _ _ _ _ M d);intros J f x y mv root l r;pose proof(mv _ M)as m;rewrite model_rename in m.
 cbn [rename_formula];unfold ap,sort in *;rewrite binary_rename,!ArithmeticArgumentPruning.unary_rename;
 rewrite ArithmeticArgumentPruning.unary_rename in l,r.
 eapply transitivity;[exact root|];apply binary_equal. all:eapply ArithmeticOperationLeaves.substitution_sort_value;
 [exact m|first[exact l|exact r]].
Qed.
Definition domain G W R k u a b A t Z (M:derives G(model W R(Succ W)))(d:derives G(sub W R k u(ap(ap(sort a)(sort b))A)t))
 (go:forall J f A',moves G J f->derives J(Eq(rn f t)(ap(ap(sort(rn f a))(sort(rn f b)))A'))->
 derives J(sub(rn f W)(rn f R)(rn f k)(rn f u)(rn f A)A')->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(application _ _ _ _ _ _ _ _ _ M d);intros J f x y mv root l r;pose proof(mv _ M)as m;rewrite model_rename in m.
 unfold ap,sort in l;rewrite binary_rename,!ArithmeticArgumentPruning.unary_rename in l.
 apply(go J f y mv);[|exact r];eapply transitivity;[exact root|];apply binary_equal;[eapply two_sorts;[exact m|exact l]|apply eq_reflexivity].
Qed.
Theorem product G W R k u a b A B t Z (M:derives G(model W R(Succ W)))(d:derives G(sub W R k u(prod a b A B)t))
 (go:forall J f A' B' v,moves G J f->derives J(Eq(rn f t)(prod(rn f a)(rn f b)A' B'))->
 derives J(shifted(rn f W)(rn f R)(rn f u)v)->derives J(sub(rn f W)(rn f R)(rn f k)(rn f u)(rn f A)A')->
 derives J(sub(rn f W)(rn f R)(Succ(rn f k))v(rn f B)B')->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect G PiNode _ _ _ _ _ _ _ _ M d);intros J f x y v mv root link l r;pose proof(mv _ M)as m;rewrite model_rename in m.
 unfold ap,sort in l;rewrite !binary_rename,!ArithmeticArgumentPruning.unary_rename in l.
 eapply(domain _ _ _ _ _ _ _ _ _ _ m l);intros I g A' mg eq left.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go I (fun i=>g(f i))A'(rn g y)(rn g v)(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)).
 - pose proof(mg _ root)as top;cbn [rename_formula]in top;rewrite binary_rename,!rename_term_comp in top.
   eapply transitivity;[exact top|];apply binary_equal;[|apply eq_reflexivity];rewrite !rename_term_comp in eq;exact eq.
 - pose proof(mg _ link)as sl;change(derives I(rename_formula g(shifted(rn f W)(rn f R)(rn f u)v)))in sl;
   unfold shifted,original in sl|-*;rewrite fact_rename in sl;cbn [List.map rename_term]in sl;rewrite !rename_term_comp in sl;exact sl.
 - unfold sub,original in left|-*;rewrite !rename_term_comp in left;exact left.
 - pose proof(mg _ r)as sr;unfold sub,original in sr|-*;rewrite fact_rename in sr;cbn [List.map next rename_term]in sr;rewrite !rename_term_comp in sr;exact sr.
Qed.
Print Assumptions product.
