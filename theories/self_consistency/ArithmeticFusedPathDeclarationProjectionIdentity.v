(** The actual normalized typing of a projection supplies its codomain
    shift even in an observer containing only source syntax and typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticNormalizedProgram ArithmeticSelectedVariableClassifier ArithmeticNormalViews ArithmeticBinaryConstructors ArithmeticTypedLambdaBody ArithmeticTypingInversion
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticTreeDeductions ArithmeticNaturalFunctionality
 ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticFusedPathDeclarationProjectionTransport.
Module ArithmeticFusedPathDeclarationProjectionIdentity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation tvar:=ArithmeticNormalizedProgram.typing_variable. Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition zero_lookup G Q n D a C (m:derives G(models Q))(num:derives G(raw Q Natural[a;Zero]))(body:derives G(ty Q n D(var a)C)):derives G(raw Q Lookup[D;Zero;C]).
Proof.
 pose(V:=normal_bound Q);pose(R:=syntax_table Q);pose(B:=Succ(syntax_bound Q));pose(T:=normal_table Q);pose(args:=[n;D;var a;C]).
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TVar V R B T(Succ V)n D a C(and_right _ _ _ m)body)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite fact_rename.
 match goal with |-derives (?A::?K) _=>pose(J:=A::K);pose(f:=fun i:nat=>5+i);pose(go:=ArithmeticSourceModelWitnesses.under_block 5 G V A);pose(actual:=here K A)end.
 pose(get:=ArithmeticRelativeHornArguments.argument J tvar R B T(Succ V)(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Var 0;Var 1;var(Var 2);Var 4]args).
 pose(ctx:=get 1 eq_refl actual);pose proof(get 2 eq_refl actual)as raw0;pose(type0:=get 3 eq_refl actual).
 cbn[args nth]in raw0;unfold up in raw0;rewrite ArithmeticArgumentPruning.unary_rename in raw0.
 pose(name:=ArithmeticTreeDeductions.unary_injective _ _ _ _ raw0).
 pose(ext:=ArithmeticRelativeHornArguments.external_premise J tvar R B T(Succ V)(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing args)).
 pose(nj:=ext 0 Natural[Var 2;Var 3]ltac:(cbn;lia)eq_refl actual);pose(lk:=ext 1 Lookup[Var 1;Var 3;Var 4]ltac:(cbn;lia)eq_refl actual).
 pose proof(go _ num)as nz;rewrite fact_rename in nz. pose proof(go _ (and_left _ _ _ m))as mq;rewrite model_rename in mq.
 assert(id:derives J(Eq(Var 3)Zero))by(eapply ArithmeticNaturalFunctionality.natural_unique;[exact mq| |exact nz];eapply ArithmeticFactTransport.transport;[|exact nj];eqs).
 eapply ArithmeticFactTransport.transport;[|exact lk];eqs.
Qed.
Definition at_body G Q n D L a A B(m:derives G(models Q))(num:derives G(raw Q Natural[a;Zero]))(norm:derives G(nf Q n(lam L(var a))))
 (typed:derives G(ty Q n D(lam L(var a))(pi A B))):derives G(raw Q Shift[Zero;A;B]).
Proof.
 pose(nx:=and_left _ _ _ (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ n L(var a)(and_right _ _ _ m)norm)).
 pose(fields:=ArithmeticTypedLambdaBody.body G _ _ _ _ n D L(var a)A B(and_right _ _ _ m)nx typed).
 exact(ArithmeticSelectedVariableClassifier.zero_shift G(syntax_bound Q)(syntax_table Q)D A B(and_left _ _ _ m)
 (zero_lookup G Q(Succ n)(xt D A)a B m num(and_right _ _ _ fields))).
Qed.
Theorem at_value G Q n D u T L a (m:derives G(models Q))(num:derives G(raw Q Natural[a;Zero]))(norm:derives G(nf Q n u))(typed:derives G(ty Q n D u T))
 (value:derives G(Eq u(lam L(var a)))):ArithmeticFusedPathDeclarationProjectionTransport.projects G Q T.
Proof.
 intros J f A B more product. pose(P:=rename_parameters f Q).
 pose proof(more _ m)as mp;rewrite ArithmeticTypedSourceTransfer.models_rename in mp. pose proof(more _ num)as nv;rewrite fact_rename in nv.
 pose proof(more _ norm)as nt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nt. pose proof(more _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ty0.
 pose proof(more _ value)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in lit.
 eapply(at_body J P(rn f n)(rn f D)(rn f L)(rn f a)A B mp nv);eapply ArithmeticFactTransport.transport;[|exact nt| |exact ty0];eqs.
Qed.
End ArithmeticFusedPathDeclarationProjectionIdentity.
Print Assumptions ArithmeticFusedPathDeclarationProjectionIdentity.at_value.
