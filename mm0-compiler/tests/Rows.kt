package ptsrk.mmzero.compiler

fun main() {
    generateSequence(::readlnOrNull).forEach { line ->
        val (binder, arity, index) = line.split(' ').map(String::toInt)
        println(encode(binder, arity, index).joinToString("") { "%02x".format(it) })
    }
}
