(** Compare two observed codomain products at possibly different typed
    prefixes of the same declaration, including under both product binders. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticFactTransport
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticRankedLookupInterfaces ArithmeticFixedOriginInterpretation
 ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedSelectedResultOffset
 ArithmeticFusedSelectedResultDeclaration ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultComparison.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Local Ltac lift m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition image F n D Z d m E U V W:=And(Eq(Add n d)m)(And(pre F n D d E)(And(Le d(O.amount F))(And(Le E(seed F))(off F Zero d Z(pi U(pi V W)))))).
Lemma image_ren F n D Z d m E U V W f:rename_formula f(image F n D Z d m E U V W)=image(O.rename_parameters f F)(rn f n)(rn f D)(rn f Z)(rn f d)(rn f m)(rn f E)(rn f U)(rn f V)(rn f W).
Proof. unfold image;cbn [rename_formula];rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticTypingOffsetOrigin.offset_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in field v].
Definition price G F Q n D Z d m E U V W A B C c a i b j p x q y (mf:derives G(cond F))(mq:derives G(models Q))(region:derives G(image F n D Z d m E U V W))
 (shape:derives G(Eq Z(pi A(pi B C))))(domain:derives G(ty(src F)n D A(srt c)))(source:derives G(ranks(src F)(Succ n)(xt D A)B C a i b j))
 (observed:derives G(ranks Q(Succ m)(xt E U)V W p x q y)):derives G(And(Eq i x)(Eq j y)).
Proof.
 assert(shift:derives G(off F Zero d(pi A(pi B C))(pi U(pi V W)))).
 {assert(li:derives G(off F Zero d Z(pi U(pi V W))))by field region;eapply ArithmeticFactTransport.transport;[|exact li];eqs. }
 pose(raw:=ArithmeticFusedSelectedResultOffset.nested G F n D d E A B C U V W(srt c)a i b j mf ltac:(field region)ltac:(field region)ltac:(field region)domain source shift).
 pose(md:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationSourcePrefix.includes G F mf))).
 refine(ArithmeticFusedPathDeclarationRootProduct.compare G(dst F)Q(Succ m)(xt E U)V W a i b j p x q y md mq _ observed).
 eapply ArithmeticFusedPathDeclarationRootProduct.retime;[apply successor;field region|exact raw].
Qed.
Definition from_source G F P Q n D Z T d m E U V W e v L A B C X Y H a x b y c i q j (mf:derives G(cond F))(mp:derives G(models P))(mq:derives G(models Q))
 (left:derives G(image F n D Z d m E U V W))(right:derives G(image F n D Z e v L A B C))
 (shape:derives G(Eq Z(pi X(pi Y H))))(normal:derives G(nf(src F)n Z))(valid:derives G(ty(src F)n D Z T))
 (first:derives G(ranks P(Succ m)(xt E U)V W a x b y))(second:derives G(ranks Q(Succ v)(xt L A)B C c i q j)):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply(ArithmeticFusedSelectedResultDeclaration.members G(src F)n D Z T X Y H _ (and_left _ _ _ (ArithmeticFusedPathDeclarationSourcePrefix.includes G F mf))normal valid shape).
 intros J f g sa ii sb jj move dom old;cbn [rename_formula].
 pose proof(move _ shape)as ss;cbn[rename_formula]in ss;rewrite !ArithmeticBinaryConstructors.binary_rename in ss.
 pose proof(move _ first)as pf;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in pf.
 pose proof(move _ second)as ps;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in ps.
 pose proof(move _ mf)as m0;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m0.
 pose(p:=price J(O.rename_parameters f F)(rename_parameters f P)_ _ _ _ _ _ _ _ _ _ _ _ g sa ii sb jj _ _ _ _ m0 ltac:(lift move mp ArithmeticTypedSourceTransfer.models_rename)ltac:(lift move left image_ren)ss dom old pf).
 pose(q0:=price J(O.rename_parameters f F)(rename_parameters f Q)_ _ _ _ _ _ _ _ _ _ _ _ g sa ii sb jj _ _ _ _ m0 ltac:(lift move mq ArithmeticTypedSourceTransfer.models_rename)ltac:(lift move right image_ren)ss dom old ps).
 apply and_intro;eapply transitivity;[apply symmetry;exact(and_left _ _ _ p)|exact(and_left _ _ _ q0)|apply symmetry;exact(and_right _ _ _ p)|exact(and_right _ _ _ q0)].
Qed.
Theorem compare G F P Q n D Z T d m E U V W e v L A B C a x b y c i q j (mf:derives G(cond F))(mp:derives G(models P))(mq:derives G(models Q))
 (left:derives G(image F n D Z d m E U V W))(right:derives G(image F n D Z e v L A B C))(normal:derives G(nf(src F)n Z))(valid:derives G(ty(src F)n D Z T))
 (first:derives G(ranks P(Succ m)(xt E U)V W a x b y))(second:derives G(ranks Q(Succ v)(xt L A)B C c i q j)):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply(ArithmeticFusedSelectedResultDeclaration.shape G F Zero d Z U V W _ mf ltac:(field left));intros J f X Y H move ss;cbn [rename_formula].
 pose proof(move _ first)as pf;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in pf.
 pose proof(move _ second)as ps;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in ps.
 exact(from_source J(O.rename_parameters f F)(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f Z)(rn f T)
 (rn f d)(rn f m)(rn f E)(rn f U)(rn f V)(rn f W)(rn f e)(rn f v)(rn f L)(rn f A)(rn f B)(rn f C)X Y H(rn f a)(rn f x)(rn f b)(rn f y)(rn f c)(rn f i)(rn f q)(rn f j)
 ltac:(lift move mf ArithmeticTypingOffsetSetup.conditions_rename)ltac:(lift move mp ArithmeticTypedSourceTransfer.models_rename)ltac:(lift move mq ArithmeticTypedSourceTransfer.models_rename)
 ltac:(lift move left image_ren)ltac:(lift move right image_ren)ss ltac:(lift move normal ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift move valid ArithmeticTypedEnvironmentSyntax.typing_rename)pf ps).
Qed.
End ArithmeticFusedSelectedResultComparison.
Print Assumptions ArithmeticFusedSelectedResultComparison.compare.
