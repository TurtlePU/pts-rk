(** The original removed declaration has the same grade at every retained
    binder. Transport the typed prefix for the original context itself,
    using the source typing at the child to form each extension. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticSelectedDeclarations ArithmeticSelectedDeclarationTransport ArithmeticSelectedDeclarationHead ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypingContext
 ArithmeticFusedSymbolicOffsetDeclaration ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicPathPrices
 ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicOffsetTemplate ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticWorkerBodyLabelledLambda ArithmeticDomainSyntax.
Module ArithmeticDevelopedDeclarationTrack.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation tr:=ArithmeticSelectedDeclarations.tracks. Local Abbreviation fr:=ArithmeticSelectedDeclarationTransport.frame. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation xt:=(binary GExtend). Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.point.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value. Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H)in field v].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition transport G F n C k i n1 C1 k1 (hn:derives G(Eq n n1))(hc:derives G(Eq C C1))(hk:derives G(Eq k k1))(old:derives G(tr F n C k i)):derives G(tr F n1 C1 k1 i).
Proof.
 pose proof(eq_subst G n n1(tr(O.rename_parameters S F)(Var 0)(shift_term C)(shift_term k)(shift_term i)))as x.
 pose proof(eq_subst G C C1(tr(O.rename_parameters S F)(shift_term n1)(Var 0)(shift_term k)(shift_term i)))as y.
 pose proof(eq_subst G k k1(tr(O.rename_parameters S F)(shift_term n1)(shift_term C1)(Var 0)(shift_term i)))as z.
 unfold inst in x,y,z;rewrite !ArithmeticSelectedDeclarations.tracks_sub,!O.parameters_inst,!instantiate_shift_term in x,y,z.
 exact(z hk(y hc(x hn old))).
Qed.
Definition hop G Q P F i p q s v ann (mp:derives G(conditions P))(incl:derives G(inc Q P))(frame:derives G(fr F P))
 (e:derives G(edge Q p q s ann v))(old:derives G(tr F(Succ(s 0))(s 1)(s 2)i)):derives G(tr F(Succ(v 0))(v 1)(v 2)i).
Proof.
 pose(data:=and_left _ _ _ e). pose(link:=and_right _ _ _ e).
 assert(en:derives G(Eq(v 0)(Succ(s 0))))by field link. assert(ec:derives G(Eq(v 1)(xt(s 1)ann)))by field link.
 assert(ek:derives G(Eq(v 2)(Succ(s 2))))by field link.
 pose(child:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ data)))).
 assert(tc:derives G(ty P (Succ(Succ(s 0)))(xt(s 1)ann)(v 4)(v 5))).
 { eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary G Q P ArithmeticNormalizedProgram.Typing _ incl child)];
 repeat first[split|apply eq_reflexivity|exact tt|apply successor;exact en|exact ec]. }
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)tc).
 eapply(transport G F(Succ(Succ(s 0)))(xt(s 1)ann)(Succ(s 2))i(Succ(v 0))(v 1)(v 2));[apply successor,symmetry;exact en|apply symmetry;exact ec|apply symmetry;exact ek|].
 eapply(ArithmeticFusedSymbolicOffsetDeclaration.open0 G P (Succ(s 0))(s 1)ann _ mp wf);intros J f c d m prev dom num.
 rewrite ArithmeticSelectedDeclarations.tracks_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticSelectedDeclarationTransport.extend J (O.rename_parameters f F)(rename_parameters f P)(Succ(rn f(s 0)))(rn f(s 1))(rn f(s 2))(rn f i)(rn f ann)c d(rn f(v 4))(rn f(v 5)));
 [lift m frame ArithmeticSelectedDeclarationTransport.frame_ren|lift m old ArithmeticSelectedDeclarations.tracks_ren|exact(and_right _ _ _ dom)|apply and_intro;[exact(and_left _ _ _ dom)|exact num]|].
 pose proof(m _ tc)as c0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in c0;exact c0.
Qed.
Definition template F i:=tr(O.up_parameters 18 F)(Succ(Var 1))(Var 2)(Var 3)(up 18 i).
Lemma eval F i f s D:val 18(template F i)(ren f Var)(slots D s)=tr(O.rename_parameters f F)(Succ(s 0))(s 1)(s 2)(rn f i).
Proof. unfold val,template;rewrite ArithmeticSelectedDeclarations.tracks_sub,ArithmeticFusedSymbolicOffsetTemplate.offset,ArithmeticFusedSymbolicOffsetTemplate.tail;reflexivity. Qed.
Lemma eval0 F i s D:val 18(template F i)Var(slots D s)=tr F(Succ(s 0))(s 1)(s 2)i.
Proof. pose proof(eval F i(fun x=>x)s D)as h. assert(ef:O.rename_parameters(fun x=>x)F=F)by(unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F)at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite ef,ArithmeticClauseRenaming.term_identity in h;exact h. Qed.
Theorem along G Q P F i p q root D0 s D (mp:derives G(conditions P))(incl:derives G(inc Q P))(frame:derives G(fr F P))
 (initial:derives G(tr F(Succ(root 0))(root 1)(root 2)i))(real:derives G(path Q p q(vertex root D0)s D)):derives G(tr F(Succ(s 0))(s 1)(s 2)i).
Proof.
 rewrite <-(eval0 F i s D);eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D(template F i)Var);
 [apply ArithmeticSelectedDeclarations.tracks_bounded|rewrite eval0;exact initial|exact real|].
 intros J f z C a v m src step old;rewrite eval in old|-*.
 eapply(hop J(rename_parameters f Q)(rename_parameters f P)(O.rename_parameters f F)(rn f i)(ren f p)(ren f q)z v a);
 [lift m mp conditions_rename|lift m incl ArithmeticTypedSourceTransfer.includes_rename|lift m frame ArithmeticSelectedDeclarationTransport.frame_ren|exact step|exact old].
Qed.
End ArithmeticDevelopedDeclarationTrack.
Print Assumptions ArithmeticDevelopedDeclarationTrack.along.
