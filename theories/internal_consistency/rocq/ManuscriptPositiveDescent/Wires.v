From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import CapRaw.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceModelWitnesses
 ArithmeticBinaryConstructors ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Record branches G sub q W R j u a b s x y v:Type:=Parts {
 head:derives G(Eq s(binary(tag q)x y));
 raised:derives G(lift sub q W R u v);
 left:derives G(action sub W R j u a x);
 right:derives G(action sub W R(next q j)v b y)
}.
Arguments head {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments raised {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments left {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments right {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Lemma pair G sub q W R j u v a b h t x y Z (M:derives G(model W R(Succ W)))
 (X:derives G(action sub W R j u(binary(tag q)a b)x))(Y:derives G(action sub W R j v(binary(tag q)h t)y))
 (use:forall J f,move G J f->forall a' b' h' t' u' v',
 branches J sub q(rn f W)(rn f R)(rn f j)(rn f u)(rn f a)(rn f b)(rn f x)a' b' u'->
 branches J sub q(rn f W)(rn f R)(rn f j)(rn f v)(rn f h)(rn f t)(rn f y)h' t' v'->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(fork _ _ _ _ _ _ _ _ _ _ _ M X);intros J f m a' b' u' eq link l r.
 pose proof(m _ M)as mm;rewrite model_rename in mm.
 pose proof(m _ Y)as yy;rewrite action_ren,binary_rename in yy.
 eapply(fork _ _ q _ _ _ _ _ _ _ _ mm yy);intros K g t0 h' t' v' eq' link' l' r'.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use K(fun i=>g(f i)) _ (rn g a')(rn g b')h' t'(rn g u')v').
 - constructor.
   + pose proof(t0 _ eq)as e;cbn [rename_formula] in e;rewrite binary_rename,rename_term_comp in e;exact e.
   + pose proof(t0 _ link)as e;rewrite lift_ren,!rename_term_comp in e;exact e.
   + pose proof(t0 _ l)as e;rewrite action_ren,!rename_term_comp in e;exact e.
   + pose proof(t0 _ r)as e;rewrite action_ren,next_rename,!rename_term_comp in e;exact e.
 - constructor;first[rewrite !rename_term_comp in eq';exact eq'|rewrite !rename_term_comp in link';exact link'|rewrite !rename_term_comp in l';exact l'|rewrite !rename_term_comp in r';exact r'].
 Unshelve. intros F D;pose proof(t0 _ (m _ D))as p;rewrite ArithmeticDomainSyntax.rename_formula_comp in p;exact p.
Qed.
