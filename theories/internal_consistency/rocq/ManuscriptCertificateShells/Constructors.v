(** Structural pricing on the original signed Context/Tree witness layouts
    and on all six typed certificate layouts, including the conversion proof. *)
From Stdlib Require Import List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassCertificateCost Require Rewrite Double Pricing Nested.
From ManuscriptCertificateShells Require Import Shell.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation env:=(nat->term).
Definition unary_shape tag x:=cell (copy(atom tag)) x.
Definition binary_shape tag x y:=unary_shape tag (cell x y).
Definition equation k (a b:env) l r:=
 let field i:=raw (a i)(b i) in let child u i:=saved u(a i)(b i) in
 match k with
 |EquationProgram.contract=>unary_shape SContract(cell(field 1)(cell(field 2)(field 3)))
 |EquationProgram.left p=>binary_shape(EquationProgram.left_tag p)(child l 1)(field 4)
 |EquationProgram.right p=>binary_shape(EquationProgram.right_tag p)(field 1)(child r 2)
 |EquationProgram.refl=>unary_shape ERefl(field 1)
 |EquationProgram.reduce=>unary_shape EReduce(child l 1)
 |EquationProgram.sym=>unary_shape ESym(child l 1)
 |EquationProgram.trans=>binary_shape ETrans(child l 1)(child r 2)
 end.
Definition witness k a:=nth 1(EquationProgram.fields k a)Zero.
Lemma equation_source k a b l r:source(equation k a b l r)=witness k a.
Proof. destruct k;reflexivity. Qed.
Lemma equation_result k a b l r z:result z(equation k a b l r)=witness k b.
Proof. destruct k;reflexivity. Qed.
Theorem signed G W V H B z d h k a b l r (M:derives G(Rewrite.table V H))(fund:derives G(Le(it 256 W)V))
 (limit:derives G(Le(Q(Double.score d h))(it 32 W)))(base:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))
 (src:derives G(Le(witness k a)(Q h)))(pieces:ready G V H B z(equation k a b l r)):
 derives G(Rewrite.row V H B z(witness k a)(witness k b)).
Proof.
 pose(assembly:=Shell.build G W V H B z d h(equation k a b l r)M fund limit base op).
 rewrite equation_source,equation_result in assembly;destruct k;exact(assembly src pieces).
Qed.
Fixpoint field_list (L:list shape):=match L with []=>copy(atom GEmpty)|x::t=>cell x(field_list t) end.
Definition six k (a b u:env):=
 let field i:=if existsb(Nat.eqb i)(Pricing.proof_slots k) then saved(u i)(a i)(b i) else raw(a i)(b i) in
 unary_shape(Pricing.tag k)(field_list(map field(Pricing.slots k))).
Lemma six_source k a b u:source(six k a b u)=Pricing.written k a.
Proof. destruct k;reflexivity. Qed.
Lemma six_result k a b u z:result z(six k a b u)=Pricing.written k b.
Proof. destruct k;reflexivity. Qed.
Theorem typing G W V H B z d h k a b u (M:derives G(Rewrite.table V H))(fund:derives G(Le(it 256 W)V))
 (limit:derives G(Le(Q(Double.score d h))(it 32 W)))(base:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))
 (src:derives G(Le(Pricing.written k a)(Q h)))(pieces:ready G V H B z(six k a b u)):
 derives G(Rewrite.row V H B z(Pricing.written k a)(Pricing.written k b)).
Proof.
 pose(assembly:=Shell.build G W V H B z d h(six k a b u)M fund limit base op).
 rewrite six_source,six_result in assembly;exact(assembly src pieces).
Qed.
Theorem selected G W V H B z d h x(M:derives G(Rewrite.table V H))(fund:derives G(Le(it 256 W)V))
 (limit:derives G(Le(Q(Double.score d h))(it 32 W)))(base:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))
 (src:derives G(Le x(Q h))):derives G(Rewrite.row V H B z x z).
Proof. exact(Shell.build G W V H B z d h(select x)M fund limit base op src tt). Qed.
Print Assumptions signed.
Print Assumptions typing.
Print Assumptions selected.
