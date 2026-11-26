(** Projection classifiers can be carried through arbitrary typed
    context extensions without forming either hidden product child. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticScopeViews ArithmeticModelCarrier
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticOffsetLookupOperations
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedSymbolicOffsetRoot ArithmeticSelectedDeclarationTransport ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticInductionSyntax ArithmeticClauseRenaming.
Module ArithmeticFusedPathDeclarationProjectionTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation frame:=ArithmeticTypingOffsetSetup.conditions.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac take m h law:=let r:=fresh in pose proof(m _ h)as r;rewrite law in r;exact r.
Definition projects G Q T:=forall J f A B,mv G J f->derives J(Eq(rn f T)(pi A B))->derives J(raw(rename_parameters f Q)Shift[Zero;A;B]).
Definition now G Q T A B (pp:projects G Q T)(e:derives G(Eq T(pi A B))):derives G(raw Q Shift[Zero;A;B]).
Proof.
 pose(f:=fun i:nat=>i). assert(m:mv G G f)by(intros H h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 assert(ty:derives G(Eq(rn f T)(pi A B)))by(rewrite ArithmeticClauseRenaming.term_identity;exact e).
 pose proof(pp G f A B m ty)as row;unfold f in row;change(derives G(fact(rn (fun i=>i)(syntax_table Q))(Succ(rn (fun i=>i)(syntax_bound Q)))Shift[Zero;A;B]))in row.
 rewrite !ArithmeticClauseRenaming.term_identity in row;exact row.
Qed.
Definition later G Q T J z(m:mv G J z)(old:projects G Q T):projects J(rename_parameters z Q)(rn z T).
Proof. intros K f A B g e;rewrite rename_term_comp in e;rewrite ArithmeticCapturedBetaEndpoint.model_comp;exact(old _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m g)e). Qed.
Definition transfer G Q R T (i:derives G(ArithmeticTypedSourceTransfer.includes Q R))(h:projects G Q T):projects G R T.
Proof. intros J f A B m e;pose proof(m _ i)as inc;rewrite ArithmeticTypedSourceTransfer.includes_rename in inc;exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ inc(h _ _ _ _ m e)). Qed.
Definition step G F n D d T H U A B (mf:derives G(frame F))(room:derives G(Le d(O.amount F)))(ty0:derives G(ty(src F)n D T H))
 (old:projects G(src F) T)(off0:derives G(off F Zero d T U))(target:derives G(Eq U(pi A B))):derives G(raw(dst F)Shift[Zero;A;B]).
Proof.
 assert(with_pi:derives G(off F Zero d T(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact off0];eqs).
 eapply(ArithmeticFusedPathDeclarationProductTransport.reflect _ _ _ _ _ _ _ _ mf with_pi);intros J f x y m eq left right;rewrite fact_rename.
 pose(P:=O.rename_parameters f F). pose proof(m _ mf)as mp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mp.
 pose proof(m _ ty0)as tyj;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in tyj.
 assert(tp:derives J(ty(src P)(rn f n)(rn f D)(pi x y)(rn f H)))by(eapply ArithmeticFactTransport.transport;[|exact tyj];eqs).
 pose(pr:=old _ _ _ _ m eq). pose(sc:=ArithmeticTypingOffsetCarrier.typed_subject J P(rn f n)(rn f D)(pi x y)(rn f H)mp tp).
 pose(ch:=ArithmeticScopeViews.node_children J ArithmeticBinaryConstructors.PiNode _ _ (rn f n)x y(ArithmeticTypingOffsetModels.scope_original _ _ mp)sc).
 eapply(ArithmeticOffsetLookupOperations.shift J(O.substitutions P)(O.scope_bound P)(O.scope_table P)(O.out_bound P)(O.out_original P)(rn f n)Zero(rn f d)x y(rn f A)(rn f B)).
 - exact(ArithmeticTypingOffsetModels.lookup_ready _ _ mp).
 - apply zero.
 - exact(transitive _ _ _ _ (m _ room)(ArithmeticTypingOffsetModels.amount_input_bound _ _ mp)).
 - exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ mp(and_left _ _ _ ch)).
 - exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ mp(and_right _ _ _ ch)).
 - exact(ArithmeticTypingOffsetModels.old_scope_fact _ _ _ _ mp pr).
 - exact left.
 - exact right.
Qed.
Theorem through G F n D d T H U (mf:derives G(frame F))(room:derives G(Le d(O.amount F)))(ty0:derives G(ty(src F)n D T H))
 (old:projects G(src F) T)(physical:derives G(off F Zero d T U)):projects G(dst F) U.
Proof.
 intros J f A B m eq. exact(step J(O.rename_parameters f F)(rn f n)(rn f D)(rn f d)(rn f T)(rn f H)(rn f U)A B ltac:(take m mf ArithmeticTypingOffsetSetup.conditions_rename)
 (m _ room)ltac:(take m ty0 ArithmeticTypedEnvironmentSyntax.typing_rename)(later _ _ _ _ _ m old)ltac:(take m physical ArithmeticTypingOffsetOrigin.offset_rename)eq).
Qed.
End ArithmeticFusedPathDeclarationProjectionTransport.
Print Assumptions ArithmeticFusedPathDeclarationProjectionTransport.through.
