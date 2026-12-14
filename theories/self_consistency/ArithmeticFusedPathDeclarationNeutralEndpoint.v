(** Reconstruct the original target application from its five strict child
    typings at the observed neutral output. All regularity, numeric grades
    and output-query bounds come from the physical site. A classifier read
    in the fixed checker may be supplied with either its actual or a
    separately computed output; functionality identifies the two. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicSite
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicProductReturn ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs
 ArithmeticCapturedBinderRows ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback ArithmeticSubstitutionCrossModel ArithmeticDevelopedReadbackAgreement
 ArithmeticDevelopedReadbackSupply ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticNormalCallBounds ArithmeticFusedZeroSelection ArithmeticCallSyntax.
Module ArithmeticFusedPathDeclarationNeutralEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation ret:=ArithmeticCapturedInnerReadCases.result. Local Abbreviation fields:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation cap:=ArithmeticFusedSymbolicTargetWindow.radius.
Local Abbreviation budget:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation res Z:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)).
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Definition children Z n D f a A B z c d:=And(ty Z n D f(pi A B))(And(ty Z n D a A)(And(ty Z n D A(srt c))
 (And(ty Z(Succ n)(ext D A)B(srt d))(ty Z n D z(srt d))))).
Lemma children_ren Z n D f a A B z c d g:rename_formula g(children Z n D f a A B z c d)=
 children(rename_parameters g Z)(rn g n)(rn g D)(rn g f)(rn g a)(rn g A)(rn g B)(rn g z)(rn g c)(rn g d).
Proof. unfold children;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition transfer G Q Z n D f a A B z c d (i:derives G(inc Q Z))(old:derives G(children Q n D f a A B z c d)):derives G(children Z n D f a A B z c d).
Proof. unfold children;repeat first [solve[eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i);field old]|apply and_intro]. Qed.
Definition slots n D f a z A B c cv d dv (i:nat):=nth i[n;D;f;a;z;A;B;c;d;cv;dv]Zero.
Definition regular G Q Z p q (s:nat->term)D j f a A B c cv d dv x h ha fr0 ar v nb na
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(incl:derives G(inc Q Z))(room:derives G(budget Q Z))
 (data:derives G(st Q p q s))(window:derives G(win(normal_bound Q)(s 1)D))
 (source:derives G(fields Q j(Succ(s 0))(s 1)f a(s 5)A B c cv d dv x h ha))
 (seen:derives G(ret ArithmeticCapturedInnerReadCases.Neutral Q(s 0)fr0 ar(s 7)(s 8)v))
 (formed:derives G(children Z(s 0)D(v 3)(v 4)na nb(s 11)c d))(r:derives G(res Z(s 0)(v 4)nb(s 11))):derives G(ty Z(s 0)D(s 8)(s 11)).
Proof.
 pose(n:=s 0). pose(w:=slots n D(v 3)(v 4)(s 11)na nb c cv d dv). pose(R:=cap(normal_bound Q)).
 pose(bb:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ data).
 pose(bounds:=ArithmeticTermTowerBounds.increasing 128 G(normal_bound Q)). pose(whole:=and_left _ _ _ seen).
 pose(op:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))).
 pose(cl:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))).
 pose(full:=ArithmeticFusedSymbolicProductReturn.normal _ _ _ _ _ _ _ _ _ _ mq mz incl room op).
 pose(nz:=ArithmeticFusedSymbolicProductReturn.normal _ _ _ _ _ _ _ _ _ _ mq mz incl room cl).
 assert(plain:derives G(nf Z n(app(v 3)(v 4))))by(eapply ArithmeticFactTransport.transport;[|exact full];eqs).
 pose(kids:=ArithmeticSourceBetaApplicationParts.children G Z n(app(v 3)(v 4))(v 3)(v 4)mz plain(eq_reflexivity _ _)).
 pose(nl:=ArithmeticJointBetaInputs.source_not_lambda G Z n(v 3)(v 4)mz plain).
 pose(ct:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [c;cv]incl ltac:(field source)).
 pose(dt:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [d;dv]incl ltac:(field source)).
 assert(steps:derives G(ArithmeticNeutralApplicationTyping.children Z w)).
 {unfold ArithmeticNeutralApplicationTyping.children,w,slots;cbn [nth];repeat first [solve[field formed]|solve[field kids]|exact nz|exact ct|exact dt|exact nl|apply and_intro]. }
 assert(out0:derives G(ArithmeticNeutralApplicationTyping.conclusion Z w)).
 { eapply (ArithmeticNeutralApplicationTyping.application G Z R w);[exact mz|exact steps|exact r|field room|field room|eapply transitive;[field bb|exact bounds]|
 eapply ArithmeticFusedSymbolicTargetWindow.bound;[exact window|field bb]|eapply left_equality;[exact whole|eapply transitive;[field bb|exact bounds]]|eapply transitive;[field bb|exact bounds]]. }
 pose(e:=symmetry _ _ _ whole). eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ out0)];eqs.
Qed.
Definition at_row G P Q n a b z t hw w (mp:derives G(conditions P))(mq:derives G(conditions Q))(left:derives G(res P n a b z))
 (op:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;a;b;t]))(read0:derives G(read Q n t hw w)):derives G(Eq z w).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact left|]. intros J f x h m ox rx.
 pose proof(m _ mp)as pm;rewrite conditions_rename in pm. pose proof(m _ mq)as qm;rewrite conditions_rename in qm.
 pose proof(m _ op)as oo;rewrite fact_rename in oo. pose proof(m _ read0)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr.
 pose(e:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ pm)(original_model _ _ qm)ox oo).
 assert(agree:derives J(read(rename_parameters f P)(rn f n)(rn f t)h(rn f z)))by(eapply ArithmeticFactTransport.transport;[|exact rx];eqs).
 exact(ArithmeticDevelopedReadbackAgreement.agree J(rename_parameters f P)(rename_parameters f Q)true(rn f n)(rn f t)h(rn f hw)(rn f z)(rn f w)pm qm agree rr).
Qed.
Theorem identify G P Q n a b z w (mp:derives G(conditions P))(mq:derives G(conditions Q))(left:derives G(res P n a b z))(right:derives G(res Q n a b w)):derives G(res Q n a b z).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact right|]. intros J f x h m op rd.
 pose proof(m _ mp)as pm;rewrite conditions_rename in pm. pose proof(m _ mq)as qm;rewrite conditions_rename in qm.
 pose proof(m _ left)as seen;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in seen.
 pose(e:=symmetry _ _ _ (at_row J(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f a)(rn f b)(rn f z)x h(rn f w)pm qm seen op rd)).
 rewrite ArithmeticNeutralClassifierReadback.receipt_ren;eapply ArithmeticNeutralClassifierReadback.close;[exact op|eapply ArithmeticFactTransport.transport;[|exact rd];eqs].
Qed.
End ArithmeticFusedPathDeclarationNeutralEndpoint.
Print Assumptions ArithmeticFusedPathDeclarationNeutralEndpoint.regular.
Print Assumptions ArithmeticFusedPathDeclarationNeutralEndpoint.identify.
