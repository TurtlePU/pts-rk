import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import ptsrk.explicit.Checker;

class Applications {
    public static void main(String[] args) throws Exception {
        byte[] certificate = Files.readAllBytes(Path.of(args[1]));
        InputStream input = switch (args[0]) {
            case "valid" -> new ByteArrayInputStream(certificate) {
                @Override public byte[] readAllBytes() { throw new AssertionError("Buffered the whole certificate"); }
            };
            // The writer is still open after the LF. Reject without asking it for another byte.
            case "bad-title" -> new InputStream() {
                int count;
                @Override public int read() {
                    if (count == 4) throw new AssertionError("Waited for data after bad header");
                    return ++count == 4 ? '\n' : 'x';
                }
            };
            // Report the broken pipe even when it breaks just after the last proof.
            case "broken-pipe" -> new InputStream() {
                final ByteArrayInputStream source = new ByteArrayInputStream(certificate);
                @Override public int read(byte[] b, int off, int len) throws IOException {
                    int n = source.read(b, off, len);
                    if (n < 0) throw new IOException("broken pipe");
                    return n;
                }
                @Override public int read() throws IOException {
                    int b = source.read();
                    if (b < 0) throw new IOException("broken pipe");
                    return b;
                }
            };
            default -> throw new IllegalArgumentException(args[0]);
        };
        System.setIn(input);
        Checker.checkStdIn();
        System.out.println("Checker.checkStdIn returned");
    }
}
